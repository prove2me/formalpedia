-- Prove2me | Theorems.hex_5c.hex_db.Thm_GlobalTheory_AmpleKaehler_mSmooth_of_wt
-- name    : GlobalTheory.AmpleKaehler.mSmooth_of_wt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:22:53.881489+00:00
-- url     : https://prove2.me/theorems/5cdbcb7d-0194-5702-ba8f-c9b48eeb318b
-- title:
--   Ample Kaehler: m Smooth of wt
-- statement:
--   The Ample Kaehler construction uses the m Smooth of wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsKaehlerFormCongr.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsKaehlerFormCongr.lean#L40-L49

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Definitions.hex_1f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjCompatibleKaehlerForms
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullWIsConj
import Definitions.hex_e9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleNsmulStatement
import Definitions.hex_8e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsArithmeticNefModelOfAmpleStatement
import Definitions.hex_53.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKaehlerFormCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.AmpleKaehler
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {σ : F →+* ℂ} {Δ : Y.Dv} {m : Var.Met Y σ Δ} {L : LB Y.X} {r : L.ι → Y.Fnˣ} {ψ : Weight Y.str σ L}

theorem GlobalTheory.AmpleKaehler.mSmooth_of_wt (hp : Presents Δ L r) (hs : ψ.IsSmooth (Y.an σ))
    (he : ∀ i, ∀ y ∈ ptsIn Y.str σ (L.U i), m.h (r i) y = Real.exp (-ψ.φ i y)) : Y.mSmooth σ Δ m := by sorry
