-- Prove2me | Theorems.hex_49.hex_0f.Thm_LateralTheory_EtaleFoundations_conePf_etale_mapping_cone_tensor_fst_proj_res_comm
-- name    : LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_tensor_fst_proj_res_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:03.903739+00:00
-- url     : https://prove2.me/theorems/490f5007-2fa5-5473-9941-8e9fb70ab521
-- title:
--   cone Pf: etale mapping cone tensor fst proj res comm
-- statement:
--   The cone Pf construction uses the etale mapping cone tensor fst proj res comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L176-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L176-L185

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

theorem LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_tensor_fst_proj_res_comm {V U : Scheme.{0}} (g : V ⟶ U) (w : ℤ) (x : Tens (mappingCone f) J U w) :
    Tens.res g (w + 1) (P1 f U w x) = P1 f V w (Tens.res g w x) := by sorry
