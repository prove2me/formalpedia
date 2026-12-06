-- Prove2me | Theorems.hex_78.hex_b2.Thm_PositivityTheory_LocInh_GaloisCommutant_phi_galCris
-- name    : PositivityTheory.LocInh.GaloisCommutant.phi_galCris
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:25:11.339254+00:00
-- url     : https://prove2.me/theorems/78b220af-ca7e-52f0-a956-f88ab472ca1a
-- title:
--   Galois Commutant: phi gal Cris
-- statement:
--   The Galois Commutant construction uses the phi gal Cris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L62-L65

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

theorem PositivityTheory.LocInh.GaloisCommutant.phi_galCris (g : GQ l) (x : ACris.ACris ℂ_[l] l) :
    ACris.phi ℂ_[l] l (ACris.galCris (Per6.toBot g) x) =
      ACris.galCris (Per6.toBot g) (ACris.phi ℂ_[l] l x) := by sorry
