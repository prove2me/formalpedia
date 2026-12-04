-- Prove2me | Theorems.hex_62.hex_a8.Thm_GroundTheory_PAdicHodge_ACris_algClToBdRField_injective
-- name    : GroundTheory.PAdicHodge.ACris.algClToBdRField_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:47:42.789626+00:00
-- url     : https://prove2.me/theorems/62a8e4b8-cb30-5e2b-94b9-fb42699c0a7c
-- title:
--   ACris: alg Cl To Bd RField injective
-- statement:
--   The ACris construction uses the alg Cl To Bd RField injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/GalSmulAlgebraMapPadicPlus.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/GalSmulAlgebraMapPadicPlus.lean#L65-L66

import Mathlib
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.ACris.algClToBdRField_injective : Function.Injective (algClToBdRField p) := by sorry
