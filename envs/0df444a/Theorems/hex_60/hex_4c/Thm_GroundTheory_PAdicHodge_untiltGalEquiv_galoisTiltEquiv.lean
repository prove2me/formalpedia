-- Prove2me | Theorems.hex_60.hex_4c.Thm_GroundTheory_PAdicHodge_untiltGalEquiv_galoisTiltEquiv
-- name    : GroundTheory.PAdicHodge.untiltGalEquiv_galoisTiltEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:02.150584+00:00
-- url     : https://prove2.me/theorems/604c511f-8594-5087-a704-46f8e3211a3a
-- title:
--   PAdic Hodge: untilt Gal Equiv galois Tilt Equiv
-- statement:
--   The PAdic Hodge construction uses the untilt Gal Equiv galois Tilt Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineWintenberger.lean#L59-L61

import Mathlib
import Definitions.hex_31.hex_5e.Def_GroundTheory_PAdicHodge_FWGalois
import Definitions.hex_5c.hex_fc.Def_GroundTheory_PAdicHodge_FWCharP
import Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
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
variable {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField C] [IsUltrametricDist C] [NormedAlgebra K C] [IsAlgClosed C]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [IsPerfectoidField C p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "C♭" => Tilt C NormedField.valuation (normInteger C) normInteger_integers p
local notation "Ω" => algebraicClosure K C
local notation "Ω♭" => algebraicClosure K♭ C♭

theorem GroundTheory.PAdicHodge.untiltGalEquiv_galoisTiltEquiv (σ : Ω ≃ₐ[K] Ω) :
    untiltGalEquiv K C p (galoisTiltEquiv K C p σ) = σ := by sorry
