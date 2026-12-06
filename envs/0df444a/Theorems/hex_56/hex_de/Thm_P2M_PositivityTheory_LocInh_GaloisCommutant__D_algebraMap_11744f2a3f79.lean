-- Prove2me | Theorems.hex_56.hex_de.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_algebraMap_11744f2a3f79
-- name    : P2M_PositivityTheory_LocInh_GaloisCommutant__D_algebraMap_11744f2a3f79
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:24:53.225233+00:00
-- url     : https://prove2.me/theorems/56de0c8a-5e5d-5cc6-8551-0bec21160224
-- title:
--   P2 M Positivity Theory Loc Inh Galois Commutant  D algebra Map 11744f2a3f79: P2 M Positivity Theory Loc Inh Galois Commutant  D algebra Map 11744f2a3f79
-- statement:
--   The P2 M Positivity Theory Loc Inh Galois Commutant  D algebra Map 11744f2a3f79 construction uses the P2 M Positivity Theory Loc Inh Galois Commutant  D algebra Map 11744f2a3f79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L38-L41

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open PositivityTheory.LocInh.GaloisCommutant
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh_GaloisCommutant__D_algebraMap_11744f2a3f79 (g : GQ l) (y : Per6.BdRp l) :
    Per6.σD g (algebraMap (Per6.BdRp l) (Per6.BdR l) y) =
      algebraMap (Per6.BdRp l) (Per6.BdR l) (Per6.toBot g • y) := by sorry

alias «PositivityTheory».«LocInh».«GaloisCommutant».«σD_algebraMap» := P2M_PositivityTheory_LocInh_GaloisCommutant__D_algebraMap_11744f2a3f79
