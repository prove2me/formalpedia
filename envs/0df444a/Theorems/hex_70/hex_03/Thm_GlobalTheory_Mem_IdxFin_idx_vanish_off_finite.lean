-- Prove2me | Theorems.hex_70.hex_03.Thm_GlobalTheory_Mem_IdxFin_idx_vanish_off_finite
-- name    : GlobalTheory.Mem.IdxFin.idx_vanish_off_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:20:29.200799+00:00
-- url     : https://prove2.me/theorems/700367da-5d12-5ffd-a00d-8ec793325eb8
-- title:
--   Idx Fin: idx vanish off finite
-- statement:
--   The Idx Fin construction uses the idx vanish off finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdxVanishOffFinite.lean#L185-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdxVanishOffFinite.lean#L185-L200

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_26.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdxVanishOffFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.IdxFin
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain

theorem GlobalTheory.Mem.IdxFin.idx_vanish_off_finite : ∀ (D : D7) (X : DivX D), IdxDefs D X → Idx.HermRat D → Idx.PrRat D → ∃ P : Finset ℕ, ∀ w, D.what₂.places.resChar w ∉ P → ∀ j, 1 ≤ j → j ≤ D.R.m → D.what₂.Ij D.what₂.mu0 j w = 0 ∧ D.what₂.jw D.what₂.mu0 j w = 0 := by sorry
