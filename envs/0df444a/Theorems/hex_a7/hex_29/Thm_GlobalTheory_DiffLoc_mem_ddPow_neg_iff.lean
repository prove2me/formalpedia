-- Prove2me | Theorems.hex_a7.hex_29.Thm_GlobalTheory_DiffLoc_mem_ddPow_neg_iff
-- name    : GlobalTheory.DiffLoc.mem_ddPow_neg_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:45:05.986852+00:00
-- url     : https://prove2.me/theorems/a7291799-929b-5695-aa83-7aa9708efb5a
-- title:
--   Diff Loc: mem dd Pow neg iff
-- statement:
--   The Diff Loc construction uses the mem dd Pow neg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemInvPowDifferentIffLocal.lean#L18-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemInvPowDifferentIffLocal.lean#L18-L84

import Mathlib
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfQuad
import Definitions.hex_38.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInvPowDifferentIffLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.HL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open GlobalTheory GlobalTheory.DiffLoc

theorem GlobalTheory.DiffLoc.mem_ddPow_neg_iff : ∀ (D : D7) (Z : LocDat D) (n : ℕ), n ≤ D.R.rS → ∀ y : D.host.E,
    y ∈ (ddS D ^ (-(n : ℤ)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ↔
      ∀ p : PlF D, (D.s.atP p).ιE y * (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) *
        (D.s.atP p).ιE (uP p : D.host.E)) ^ n ∈ (Z.M p).L.O := by sorry
