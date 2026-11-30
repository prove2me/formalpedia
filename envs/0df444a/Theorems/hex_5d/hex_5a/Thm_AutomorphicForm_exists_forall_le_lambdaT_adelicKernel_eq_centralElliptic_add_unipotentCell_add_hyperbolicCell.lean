-- Prove2me | Theorems.hex_5d.hex_5a.Thm_AutomorphicForm_exists_forall_le_lambdaT_adelicKernel_eq_centralElliptic_add_unipotentCell_add_hyperbolicCell
-- name    : AutomorphicForm.exists_forall_le_lambdaT_adelicKernel_eq_centralElliptic_add_unipotentCell_add_hyperbolicCell
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:28:53.89515+00:00
-- url     : https://prove2.me/theorems/5d5aef7b-4dec-57e9-a4bd-a6a5e7f610df
-- title:
--   Pointwise cell decomposition of the truncated GL₂ adelic kernel
-- statement:
--   Let $K$ be a number field, $\Phi_K$ a set of $\mathrm{GL}_2(\mathbb{A}_K)$, and $f:\mathrm{GL}_2(\mathbb{A}_K)\to\mathbb{C}$ continuous with compact support. Throughout, the truncation and constant-term operators are taken with respect to the measure $\nu$ of `productionPinsOf K ΦK …`, namely the additive Haar measure of $\mathbb{A}_K$ conditioned to the box `adelicBox K` (infinite part in the fundamental domain of the lattice basis, finite part the integral adeles), and with respect to the unipotent parametrisation $t\mapsto\begin{pmatrix}1&t\\0&1\end{pmatrix}$ and the height `adelicHeight K`; the set $\Phi_K$, the level subgroups $M\mapsto$ `principalLevel` $\sqcap$ `finiteAdelicGL2Subgroup` and the Hecke generators enter only through the fields `D`, `U`, `gen` of the pins, which neither operator uses. The assertion is that there exists $R_0\in\mathbb{R}$ such that for every $R\ge R_0$, every $x\in\mathrm{GL}_2(\mathbb{A}_K)$ and every idele $z\in\mathbb{A}_K^\times$, writing $g=z\cdot x$ with $z$ viewed as the scalar matrix, the value at $g$ of `lambdaT` at cutoff $e^{R}$ applied to $y\mapsto K_f(x,y)=\sum^{\mathrm{f}}_{\gamma\in\mathrm{GL}_2(K)}f(x^{-1}\gamma y)$ (that is, $K_f(x,g)$ minus, when `adelicHeight K` $g>e^{R}$, the integral over $t$ of $K_f(x,u(t)g)$) equals the sum of: the central and elliptic partial sums $\sum^{\mathrm{f}}_{\gamma\in\mathrm{centralCell}}f(x^{-1}\gamma g)$ and $\sum^{\mathrm{f}}_{\gamma\in\mathrm{ellipticCell}}$; the unipotent partial sum minus the indicator of $\{$ `adelicHeight K` $>e^{R}\}$ times the constant term of $y\mapsto\sum^{\mathrm{f}}_{\gamma}f(x^{-1}\gamma y)$ over those $\gamma$ with $\gamma_{10}=0$ and $\gamma_{00}/\gamma_{11}=1$; and the hyperbolic partial sum minus the corresponding truncation term over those $\gamma$ with $\gamma_{10}=0$ and $\gamma_{00}/\gamma_{11}\ne 1$. Here the four cells are the subsets of $\mathrm{GL}_2(K)$ cut out by `IsCentralType`, `IsEllipticType`, `IsUnipotentType`, `IsHyperbolicType` on the underlying matrix, and all sums are finsums.
--
--   This is the pointwise cell decomposition of Arthur's truncated kernel for $\mathrm{GL}_2$ over a number field: above a cutoff depending only on the support of $f$, only upper-triangular rational points contribute to the constant term, and these split according to whether the ratio of diagonal entries is $1$ or not, so that the truncation attaches entirely to the unipotent and hyperbolic cells. It feeds the subsequent statement on integrability over the relevant domain and the value of the integral of the parabolic (hyperbolic plus unipotent) contribution.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_AutomorphicForm_exists_forall_le_lambdaT_adelicKernel_eq_centralElliptic_add_unipotentCell_add_hyperbolicCell.lean

import Definitions.hex_80.hex_86.Def_AutomorphicForm_TwistedOrbital
import Definitions.hex_4c.hex_e1.Def_AutomorphicForm_FormalBaseChange
import Definitions.hex_c4.hex_7a.Def_NumberField_PrincipalLevel
import Definitions.hex_c8.hex_4b.Def_NumberField_TateGlobalZeta
import Definitions.hex_e3.hex_d4.Def_LanglandsTunnell_ConverseData
import Definitions.hex_f0.hex_21.Def_LocalLanglands_HeckeCosetLocal
import Definitions.hex_5a.hex_93.Def_M4aHerbrand_GenuineDescent
import Definitions.hex_12.hex_6f.Def_TwistedNormClasses
import Definitions.hex_1c.hex_9c.Def_AdelicDock_LocalEmbedding
import Definitions.hex_d3.hex_7e.Def_AutomorphicForm_GL2ConjugacyCells
import Definitions.hex_95.hex_c5.Def_AutomorphicForm_LocalOrbitalBase
import Definitions.hex_2b.hex_1d.Def_AutomorphicForm_IsotypicCuspSpace
import Definitions.hex_96.hex_d8.Def_AutomorphicForm_SmoothAutomorphicFnAt
import Definitions.hex_b9.hex_8b.Def_AutomorphicForm_TwistedGeometricRemainder
import Definitions.hex_f7.hex_44.Def_AutomorphicForm_SatakeCombinationCoeff
import Definitions.hex_ce.hex_c7.Def_AutomorphicForm_CanonicalTruncationDomain
import Definitions.hex_cc.hex_07.Def_AutomorphicForm_GeometricRemainder
import Definitions.hex_a4.hex_de.Def_AutomorphicForm_TwistedAdelicKernel
import Definitions.hex_92.hex_ca.Def_AutomorphicForm_SigmaAdelicAction
import Definitions.hex_64.hex_86.Def_AutomorphicForm_AdelicKernel
import Definitions.hex_37.hex_22.Def_AutomorphicForm_TruncationOperator
import Definitions.hex_8d.hex_88.Def_NumberField_AdelicHeight

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open MeasureTheory NumberField NumberField.AdelicLevel NumberField.AdelicBox NumberField.AdelicHaar
open IsDedekindDomain
open scoped TensorProduct Pointwise ComplexConjugate
open AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering

attribute [local instance] NumberField.AdelicHaar.glBorel

theorem AutomorphicForm.exists_forall_le_lambdaT_adelicKernel_eq_centralElliptic_add_unipotentCell_add_hyperbolicCell
    (K : Type) [Field K] [NumberField K]
    (ΦK : Set (AdelicGL2 (𝓞 K) K))
    (f : AdelicGL2 (𝓞 K) K → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ (x : AdelicGL2 (𝓞 K) K) (z : (AdeleRing (𝓞 K) K)ˣ),
        (@AutomorphicForm.lambdaT _
              (productionPinsOf K ΦK (fun M => principalLevel (𝓞 K) K M ⊓ finiteAdelicGL2Subgroup K)
                (fun v => heckeGen (𝓞 K) K v) (adelicBox K)).nS _ _
              (productionPinsOf K ΦK (fun M => principalLevel (𝓞 K) K M ⊓ finiteAdelicGL2Subgroup K)
                (fun v => heckeGen (𝓞 K) K v) (adelicBox K)).ν
              (fun t => AutomorphicForm.unipotentGL2 t)
              (NumberField.AdelicHeight.adelicHeight K) (Real.exp R)
              (fun y => AutomorphicForm.adelicKernel K f x y)
              (AutomorphicForm.centralScalar (𝓞 K) K z * x)) =
        (AutomorphicForm.adelicKernelCentralPart K f x (AutomorphicForm.centralScalar (𝓞 K) K z * x) +
            AutomorphicForm.adelicKernelEllipticPart K f x (AutomorphicForm.centralScalar (𝓞 K) K z * x)) +
        ((AutomorphicForm.adelicKernelUnipotentPart K f x (AutomorphicForm.centralScalar (𝓞 K) K z * x) -
              Set.indicator (AutomorphicForm.highSet (NumberField.AdelicHeight.adelicHeight K) (Real.exp R))
              (@AutomorphicForm.constantTerm _
                (productionPinsOf K ΦK (fun M => principalLevel (𝓞 K) K M ⊓ finiteAdelicGL2Subgroup K)
                  (fun v => heckeGen (𝓞 K) K v) (adelicBox K)).nS _ _
                (productionPinsOf K ΦK (fun M => principalLevel (𝓞 K) K M ⊓ finiteAdelicGL2Subgroup K)
                  (fun v => heckeGen (𝓞 K) K v) (adelicBox K)).ν
                (fun t => AutomorphicForm.unipotentGL2 t)
                (fun y => ∑ᶠ γ ∈ {γ : GL (Fin 2) K |
                  (γ : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∧
                    (γ : Matrix (Fin 2) (Fin 2) K) 0 0 / (γ : Matrix (Fin 2) (Fin 2) K) 1 1 = 1},
                  f (x⁻¹ * AutomorphicForm.globalPoints (𝓞 K) K γ * y)))
              (AutomorphicForm.centralScalar (𝓞 K) K z * x))) +
        ((AutomorphicForm.adelicKernelHyperbolicPart K f x (AutomorphicForm.centralScalar (𝓞 K) K z * x) -
              Set.indicator (AutomorphicForm.highSet (NumberField.AdelicHeight.adelicHeight K) (Real.exp R))
              (@AutomorphicForm.constantTerm _
                (productionPinsOf K ΦK (fun M => principalLevel (𝓞 K) K M ⊓ finiteAdelicGL2Subgroup K)
                  (fun v => heckeGen (𝓞 K) K v) (adelicBox K)).nS _ _
                (productionPinsOf K ΦK (fun M => principalLevel (𝓞 K) K M ⊓ finiteAdelicGL2Subgroup K)
                  (fun v => heckeGen (𝓞 K) K v) (adelicBox K)).ν
                (fun t => AutomorphicForm.unipotentGL2 t)
                (fun y => ∑ᶠ γ ∈ {γ : GL (Fin 2) K |
                  (γ : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∧
                    (γ : Matrix (Fin 2) (Fin 2) K) 0 0 / (γ : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 1},
                  f (x⁻¹ * AutomorphicForm.globalPoints (𝓞 K) K γ * y)))
              (AutomorphicForm.centralScalar (𝓞 K) K z * x))) := by sorry
