-- Prove2me | Theorems.hex_70.hex_0a.Thm_GlobalTheory_EtaleExactLat_DD_exact_lattice
-- name    : GlobalTheory.EtaleExactLat.DD_exact_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:32.987073+00:00
-- url     : https://prove2.me/theorems/700ab1e0-5b7b-5a04-8527-863b61539626
-- title:
--   Etale Exact Lat: DD exact lattice
-- statement:
--   The Etale Exact Lat construction uses the DD exact lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExactOfTieLattice.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExactOfTieLattice.lean#L95-L104

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_94.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactOfTieLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaleExactLat
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries

theorem GlobalTheory.EtaleExactLat.DD_exact_lattice : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (H : LocHW l P) (E : LocFon l P AI H) (K LL : FinExt l) (s : ℕ) (h : Good K s LL) (T' T T'' : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (f : LatHom T'.L T.L) (g : LatHom T.L T''.L), Function.Injective f.f → (∀ z ∈ T''.L.T, ∃ x ∈ T.L.T, g.f x = z) → (∀ x ∈ T.L.T, g.f x = 0 ↔ ∃ y ∈ T'.L.T, f.f y = x) → Function.Injective ((H.W K s LL h).map f) ∧ Function.Surjective ((H.W K s LL h).map g) ∧ Function.Exact ((H.W K s LL h).map f) ((H.W K s LL h).map g) := by sorry
