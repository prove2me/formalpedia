-- Prove2me | Theorems.hex_b9.hex_c8.Thm_LateralTheory_EtaleFoundations_conePf_etale_mapping_cone_pairing_snd_comp_lift
-- name    : LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_pairing_snd_comp_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:03.721157+00:00
-- url     : https://prove2.me/theorems/b9c8481d-0f85-5daf-b88a-913b48e4ab79
-- title:
--   cone Pf: etale mapping cone pairing snd comp lift
-- statement:
--   The cone Pf construction uses the etale mapping cone pairing snd comp lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L137-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L137-L143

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

theorem LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_pairing_snd_comp_lift (hc : τ.Compat τ' f (𝟙 J) u) (U : Scheme.{0}) (w : ℤ) :
    (τ'.lift U w).comp (P2 f U w) = (secL ((mappingCone.snd u).v w w (add_zero w)) U).comp ((σ τ τ' f u hc).lift U w) := by sorry
