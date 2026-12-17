-- Prove2me | Theorems.hex_ab.hex_69.Thm_GlobalTheory_AmpleKaehler_curvMet_eq
-- name    : GlobalTheory.AmpleKaehler.curvMet_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:23:31.801632+00:00
-- url     : https://prove2.me/theorems/ab696814-ea88-5f1e-9015-aa6d97ca0aec
-- title:
--   Ample Kaehler: curv Met eq
-- statement:
--   The Ample Kaehler construction uses the curv Met eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsKaehlerFormCongr.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsKaehlerFormCongr.lean#L51-L62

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
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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

theorem GlobalTheory.AmpleKaehler.curvMet_eq (hp : Presents Δ L r) (hs : ψ.IsSmooth (Y.an σ))
    (he : ∀ i, ∀ y ∈ ptsIn Y.str σ (L.U i), m.h (r i) y = Real.exp (-ψ.φ i y))
    (c : AlgChart Y.str σ Y.dim) (y : Pts Y σ) (hy : y ∈ c.e.source) (ξ : Fin Y.dim → ℂ) :
    curvMet m c y ξ = curvForm ψ c y ξ := by sorry
