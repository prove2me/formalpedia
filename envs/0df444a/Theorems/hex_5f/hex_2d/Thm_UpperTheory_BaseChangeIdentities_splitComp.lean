-- Prove2me | Theorems.hex_5f.hex_2d.Thm_UpperTheory_BaseChangeIdentities_splitComp
-- name    : UpperTheory.BaseChangeIdentities.splitComp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:07:41.044111+00:00
-- url     : https://prove2.me/theorems/5f2d0890-9ba6-5e59-ad68-bc71d370415c
-- title:
--   Base Change Identities: split Comp
-- statement:
--   The Base Change Identities construction uses the split Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/SplitComp.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/SplitComp.lean#L11-L21

import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_2d.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_SplitComp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.BaseChangeIdentities

theorem UpperTheory.BaseChangeIdentities.splitComp (H : GlobalTheory.BcSpeh.BcSpeh) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (hE : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal)
    (n : ℕ) (hn : 1 ≤ n) (π : Submodule ℂ (UA E n → ℂ)) (hπ : IsAutRepU π) :
    ∃ P : ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → SmIrr (GL (Fin n) (w.adicCompletion E)),
      ∀ w (hw : IsSplitAt w), IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) (P w hw).ρ := by sorry
