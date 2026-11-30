-- Prove2me | Theorems.hex_d1.hex_21.Thm_LateralTheory_EtaleFoundations_conePf_etale_mapping_cone_pairing_fst_comp_lift
-- name    : LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_pairing_fst_comp_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:08.064136+00:00
-- url     : https://prove2.me/theorems/d1216a14-1d56-55c9-a8b6-cbea14498557
-- title:
--   cone Pf: etale mapping cone pairing fst comp lift
-- statement:
--   The cone Pf construction uses the etale mapping cone pairing fst comp lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L129-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L129-L135

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.conePf
noncomputable section
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]
variable {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')

theorem LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_pairing_fst_comp_lift (hc : τ.Compat τ' f (𝟙 J) u) (U : Scheme.{0}) (w : ℤ) :
    (τ.lift U (w + 1)).comp (P1 f U w) = (secL ((mappingCone.fst u).1.v w (w + 1) rfl) U).comp ((σ τ τ' f u hc).lift U w) := by sorry
