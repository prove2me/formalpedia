-- Prove2me | Theorems.hex_93.hex_0b.Thm_GlobalTheory_HermCoordEquiv_pair_eq
-- name    : GlobalTheory.HermCoordEquiv.pair_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:42:58.945106+00:00
-- url     : https://prove2.me/theorems/930badd7-02aa-55ec-88ee-21bc328bd409
-- title:
--   Herm Coord Equiv: pair eq
-- statement:
--   The Herm Coord Equiv construction uses the pair eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianCoordinatesHomeomorph.lean#L73-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianCoordinatesHomeomorph.lean#L73-L93

import Mathlib
import Definitions.hex_4e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoordPair
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCoordinatesHomeomorph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory.SWC GlobalTheory.HermSD
noncomputable section
open GlobalTheory GlobalTheory.HermCoordEquiv
open GlobalTheory.GaussMean.OneVec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R]

theorem GlobalTheory.HermCoordEquiv.pair_eq (h : IsCMExt F E σ) {n : ℕ} (S T : HermR R σ n) :
    pairHerm R σ n S T = coordPair R σ n (hermCoord R σ S) (hermCoord R σ T) := by sorry
