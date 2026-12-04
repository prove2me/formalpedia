-- Prove2me | Theorems.hex_c8.hex_3f.Thm_Formalism_IndefR_Eqv_KerDiag_vanish_KfLow
-- name    : Formalism.IndefR.Eqv.KerDiag.vanish_KfLow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:36.186022+00:00
-- url     : https://prove2.me/theorems/c83f013e-e4c7-5455-8467-b0c93f100139
-- title:
--   Ker Diag: vanish Kf Low
-- statement:
--   The Ker Diag construction uses the vanish Kf Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/VanishTranslates.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/VanishTranslates.lean#L45-L50

import Definitions.hex_e5.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThFEquivOf
import Definitions.hex_d7.hex_07.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IoUniq
import Definitions.hex_71.hex_ed.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VanishKfLow
import Definitions.hex_3f.hex_9e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VanishTranslates
import Theorems.hex_44.hex_89.Thm_UpperTheory_Reformulated_B_LowTypeThetaMapVanishing_vanish_KfLow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {S : D.what₂.Tau → SPar} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
  (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ)
open Classical

theorem Formalism.IndefR.Eqv.KerDiag.vanish_KfLow {T : MMap M} (hT : T ∈ Mult θ M J χ)
    (hlow : ∀ v : ∀ ρ, lowT M ρ, T (fun ρ => v ρ) = 0) :
    ∀ (s : Finset D.what₂.Tau) (v : M.Vec), (∀ τ ∈ s, v τ ∈ KfLow M τ) →
      (∀ τ ∉ s, ∃ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∃ w0 : lowT M τ,
        (v τ : M.H τ) = M.rep τ g ((w0 : M.sm τ) : M.H τ)) → T v = 0 := by sorry
