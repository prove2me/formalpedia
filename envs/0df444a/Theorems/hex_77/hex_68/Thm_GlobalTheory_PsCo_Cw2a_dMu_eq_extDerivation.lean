-- Prove2me | Theorems.hex_77.hex_68.Thm_GlobalTheory_PsCo_Cw2a_dMu_eq_extDerivation
-- name    : GlobalTheory.PsCo.Cw2a.dMu_eq_extDerivation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:16:00.133319+00:00
-- url     : https://prove2.me/theorems/7768e360-0ea4-538f-a29e-f00412058b20
-- title:
--   Cw2a: d Mu eq ext Derivation
-- statement:
--   The Cw2a construction uses the d Mu eq ext Derivation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DMuEqExtDerivation.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DMuEqExtDerivation.lean#L13-L21

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_3c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OptionEquivLeftRenameSomeComplexEqC
import Definitions.hex_3a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMuEqExtDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Cw2a

theorem GlobalTheory.PsCo.Cw2a.dMu_eq_extDerivation {n L : ℕ} (ε : Fin n → Bool) (x : Mode ε) :
    dMu L ε x = mkDerivation ℂ (fun w : Option (Fin L ⊕ EntIdx n) => match w with
      | none => (0 : MvPolynomial (Option (Fin L ⊕ EntIdx n)) ℂ)
      | some v => rename some (dL L ε x (X v))) := by sorry
