-- Prove2me | Theorems.hex_7d.hex_95.Thm_P2M_GlobalTheory_Cris_ChernExists_isUnit_of___eb41e8e991fb
-- name    : P2M_GlobalTheory_Cris_ChernExists_isUnit_of___eb41e8e991fb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:43:07.536947+00:00
-- url     : https://prove2.me/theorems/7d957eaa-e2ff-5693-b3af-658cfaa0e413
-- title:
--   P2 M Global Theory Cris Chern Exists is Unit of   eb41e8e991fb: P2 M Global Theory Cris Chern Exists is Unit of   eb41e8e991fb
-- statement:
--   The P2 M Global Theory Cris Chern Exists is Unit of   eb41e8e991fb construction uses the P2 M Global Theory Cris Chern Exists is Unit of   eb41e8e991fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L33-L38

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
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
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}

theorem P2M_GlobalTheory_Cris_ChernExists_isUnit_of___eb41e8e991fb (T : Thick γ s) {u : T.B} (hu : IsUnit (T.π u)) : IsUnit u := by sorry

alias «GlobalTheory».«Cris».«ChernExists».«isUnit_of_π» := P2M_GlobalTheory_Cris_ChernExists_isUnit_of___eb41e8e991fb
