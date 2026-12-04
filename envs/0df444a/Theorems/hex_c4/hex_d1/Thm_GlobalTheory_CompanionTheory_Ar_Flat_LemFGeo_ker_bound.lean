-- Prove2me | Theorems.hex_c4.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LemFGeo_ker_bound
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo.ker_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:08:05.687856+00:00
-- url     : https://prove2.me/theorems/c4d19986-28fb-5f50-bd19-e74f38dfad38
-- title:
--   Lem FGeo: ker bound
-- statement:
--   The Lem FGeo construction uses the ker bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightCharFreeGeometric.lean#L95-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightCharFreeGeometric.lean#L95-L195

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_74.hex_61.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KernelRankBoundNormValuationStatement
import Definitions.hex_34.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeKernelRankBoundNormStatement
import Definitions.hex_a7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperMultiplicationKernelStatement
import Definitions.hex_6e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteKernelNonzeroStatement
import Definitions.hex_72.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormalGermLocalStatement
import Definitions.hex_35.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientOfPowerFnsStatement
import Definitions.hex_c5.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFnsStatement
import Definitions.hex_ea.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLatticeStatement
import Definitions.hex_28.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientBilinearStatement
import Definitions.hex_9e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightCharFreeGeometric
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo.ker_bound {d d' : ℕ} {L : Type} [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    (P : Matrix (Fin d') (Fin d) k) (ρ ρb A : Matrix (Fin d) (Fin d) k) (ρB ρbB AB : Matrix (Fin d') (Fin d') k)
    (Sa Sb : Module.End k L) (j : L →ₗ[k] (Fin d → k)) (hs : Function.Surjective P.mulVec)
    (hi : Function.Injective j) (hk : ∀ u, P.mulVec u = 0 ↔ u ∈ LinearMap.range j)
    (h1 : P * ρ = ρB * P) (h2 : P * ρb = ρbB * P) (hA : A = P.transpose * AB * P)
    (hja : ∀ v, j (Sa v) = ρ.mulVec (j v)) (hjb : ∀ v, j (Sb v) = ρb.mulVec (j v)) :
    Module.finrank k (LinearMap.ker (Tm ρ ρb A)) ≤
      Module.finrank k (LinearMap.ker Sb) + Module.finrank k (LinearMap.ker (Tm ρB ρbB AB)) +
        Module.finrank k (LinearMap.ker Sa) := by sorry
