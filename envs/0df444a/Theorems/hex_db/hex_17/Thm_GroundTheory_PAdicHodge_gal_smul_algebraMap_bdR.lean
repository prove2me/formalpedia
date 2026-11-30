-- Prove2me | Theorems.hex_db.hex_17.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bdR
-- name    : GroundTheory.PAdicHodge.gal_smul_algebraMap_bdR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:41:34.926682+00:00
-- url     : https://prove2.me/theorems/db1778c3-068e-5c5b-9d7f-77ab2ed42086
-- title:
--   PAdic Hodge: gal smul algebra Map bd R
-- statement:
--   The PAdic Hodge construction uses the gal smul algebra Map bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L149-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L149-L158

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.gal_smul_algebraMap_bdR (σ : Gal(PadicAlgCl p/K)) (q : ℚ_[p]) :
    σ • algebraMap ℚ_[p] 𝔹 q = algebraMap ℚ_[p] 𝔹 q := by sorry
