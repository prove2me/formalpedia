-- Prove2me | Theorems.hex_50.hex_58.Thm_P2M_GlobalTheory_HodgeCoh_hodgePull_hodgeTrace___ed5be90e534f
-- name    : P2M_GlobalTheory_HodgeCoh_hodgePull_hodgeTrace___ed5be90e534f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:50.05248+00:00
-- url     : https://prove2.me/theorems/50589468-788f-5f1d-8e4f-746a205b345a
-- title:
--   P2 M Global Theory Hodge Coh hodge Pull hodge Trace   ed5be90e534f: P2 M Global Theory Hodge Coh hodge Pull hodge Trace   ed5be90e534f
-- statement:
--   The P2 M Global Theory Hodge Coh hodge Pull hodge Trace   ed5be90e534f construction uses the P2 M Global Theory Hodge Coh hodge Pull hodge Trace   ed5be90e534f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L277-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L277-L328

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh

theorem P2M_GlobalTheory_HodgeCoh_hodgePull_hodgeTrace___ed5be90e534f : ∀ {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k} {f : X' ⟶ X} [IsFinite f] [Etale f] (hf : f ≫ s = s') (V : X.Opens) (j q : ℕ) (x : hodgeH s' j q), hodgePull (f := V.ι) (s' := V.ι ≫ s) rfl j q (hodgeTrace hf j q x) = hodgeTrace (f := f ∣_ V) (s := V.ι ≫ s) (s' := (f ⁻¹ᵁ V).ι ≫ s') (by rw [← hf, ← Category.assoc, morphismRestrict_ι, Category.assoc]) j q (hodgePull (f := (f ⁻¹ᵁ V).ι) rfl j q x) := by sorry

alias «GlobalTheory».«HodgeCoh».«hodgePull_hodgeTrace_ι» := P2M_GlobalTheory_HodgeCoh_hodgePull_hodgeTrace___ed5be90e534f
