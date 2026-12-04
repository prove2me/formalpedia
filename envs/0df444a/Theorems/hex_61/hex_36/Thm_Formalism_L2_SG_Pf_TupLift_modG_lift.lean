-- Prove2me | Theorems.hex_61.hex_36.Thm_Formalism_L2_SG_Pf_TupLift_modG_lift
-- name    : Formalism.L2.SG.Pf.TupLift.modG_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:59:37.260679+00:00
-- url     : https://prove2.me/theorems/6136db79-b267-5dd4-8616-40608d96a621
-- title:
--   Tup Lift: mod G lift
-- statement:
--   The Tup Lift construction uses the mod G lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupLift.lean#L75-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupLift.lean#L75-L127

import Mathlib
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Definitions.hex_41.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupGlob
import Definitions.hex_94.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_DiffIdealNeBot
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupLift
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Pf.TupOrb
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.TupLift.modG_lift {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {F₁ : LFlag S r T'}
    (hT : T' ≠ 0) (hL : IsLift Λ F₁) (hC : IsFixedConv Λ g F₁) (hFΛ : ∀ c, frame F c ∈ Λ)
    {ν m : S.V ≃ₗ[E] S.V} (hν : IsAutLam S Λ ν) (hm : m ∈ NLam Λ F₁)
    {U U' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
    (hνF : ∀ b, ν (frame F b) = ∑ c, U c b • frame F c) (hmF : ∀ b, m (frame F₁ b) = ∑ c, U' c b • frame F₁ c)
    (hTie : ∀ P : HeightOneSpectrum (𝓞 E), (g : 𝓞 E) ∈ P.asIdeal → ∀ c b, ∃ s : 𝓞 E, s ∉ P.asIdeal ∧
      ∃ o : 𝓞 E, (s : E) * (U c b - U' c b) = (g : E) * o)
    (h1 : ∀ c, ModG S Λ g (frame F₁ c - frame F c)) (b : Fin (r + 1)) :
    ModG S Λ g (ν⁻¹ (m (frame F₁ b)) - frame F b) := by sorry
