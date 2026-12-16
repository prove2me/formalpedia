-- Prove2me | Theorems.hex_bc.hex_ab.Thm_GlobalTheory_TwU_latBack_seam_lat
-- name    : GlobalTheory.TwU.latBack_seam_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:10:36.674265+00:00
-- url     : https://prove2.me/theorems/bcab58c2-c05c-5ba7-90c7-f77b5e385b9d
-- title:
--   Tw U: lat Back seam lat
-- statement:
--   The Tw U construction uses the lat Back seam lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicLatAtRep.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicLatAtRep.lean#L12-L20

import Mathlib
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLatBack
import Definitions.hex_2b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatBackSeamLat
import Definitions.hex_85.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicLatAtRep
import Theorems.hex_fa.hex_75.Thm_GlobalTheory_LatticeBackSeam_latBack_seam_lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwU

theorem GlobalTheory.TwU.latBack_seam_lat {D : D7} {X : Fields} (s : Seam D X) {n : ℕ} (N : Submodule (𝓞 X.E) (Sp X.E n)) :
    latBack s (s.lat N) = N := by sorry
