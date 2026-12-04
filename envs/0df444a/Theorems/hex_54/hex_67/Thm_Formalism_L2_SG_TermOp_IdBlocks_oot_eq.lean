-- Prove2me | Theorems.hex_54.hex_67.Thm_Formalism_L2_SG_TermOp_IdBlocks_oot_eq
-- name    : Formalism.L2.SG.TermOp.IdBlocks.oot_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:10.712509+00:00
-- url     : https://prove2.me/theorems/5467c18f-9696-5161-ad50-fe85a55160b8
-- title:
--   Id Blocks: oot eq
-- statement:
--   The Id Blocks construction uses the oot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L672-L703
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L672-L703

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : HidaSetting D}

theorem Formalism.L2.SG.TermOp.IdBlocks.oot_eq {u : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (t : GTerm X u u F0 F0 what₂ what₂)
    (hΩ : IsSFund X.B.I (ROinf t) (FundOf t)) (hγ : t.pt.1⁻¹ ∈ X.NinfU u)
    (hRc : (ROinf t).Countable) (hRm : ∀ a ∈ ROinf t, ∀ b ∈ ROinf t, a * b ∈ ROinf t)
    (hRi : ∀ a ∈ ROinf t, a⁻¹ ∈ ROinf t) (hRN : ROinf t ⊆ X.NinfU u) (hirr : PiIrr X u)
    (hHf : X.muH u Set.univ ≠ ⊤) (hΩf : X.muN u (FundOf t) ≠ ⊤) :
    OOt t = (starRingEnd ℂ (X.psiInfU u t.pt.1⁻¹) *
      (((X.muN u).real (FundOf t) * (X.muH u).real Set.univ / Module.finrank ℂ (X.Vpi u) : ℝ) : ℂ)) •
        ContinuousLinearMap.id ℂ (X.Vpi u) := by sorry
