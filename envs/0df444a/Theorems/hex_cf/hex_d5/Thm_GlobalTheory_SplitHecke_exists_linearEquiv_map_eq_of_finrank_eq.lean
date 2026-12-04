-- Prove2me | Theorems.hex_cf.hex_d5.Thm_GlobalTheory_SplitHecke_exists_linearEquiv_map_eq_of_finrank_eq
-- name    : GlobalTheory.SplitHecke.exists_linearEquiv_map_eq_of_finrank_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:41:21.266371+00:00
-- url     : https://prove2.me/theorems/cfd5d3de-82e2-532e-8d61-7cf83fb4e638
-- title:
--   Split Hecke: exists linear Equiv map eq of finrank eq
-- statement:
--   The Split Hecke construction uses the exists linear Equiv map eq of finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLinearEquivMapEqOfFinrankEq.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLinearEquivMapEqOfFinrankEq.lean#L9-L37

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_66.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLinearEquivMapEqOfFinrankEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke

theorem GlobalTheory.SplitHecke.exists_linearEquiv_map_eq_of_finrank_eq {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (W W' : Submodule k V)
    (h : Module.finrank k W = Module.finrank k W') :
    ∃ e : V ≃ₗ[k] V, W.map e.toLinearMap = W' := by sorry
