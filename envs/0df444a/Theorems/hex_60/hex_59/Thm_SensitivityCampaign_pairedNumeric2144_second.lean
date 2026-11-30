-- Prove2me | Theorems.hex_60.hex_59.Thm_SensitivityCampaign_pairedNumeric2144_second
-- name    : SensitivityCampaign.pairedNumeric2144_second
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-11-29T10:23:26.428256+00:00
-- url     : https://prove2.me/theorems/60599bcb-8794-5908-bd1f-9a15447d460e
-- title:
--   Paired numerical transfers in the second five-stage period
-- statement:
--   In the second period of the certificate, every selected upward witness passes the gain check and every ordered pair of ranks passes the downward witness check in all four paired stages.
-- source:
--   Ten-stage elementary profile certificate for a separation exponent of 2.144.

import Definitions.hex_80.hex_fd.Def_SensitivityPairedCertificate2144

theorem SensitivityCampaign.pairedNumeric2144_second :
    ((∀ code ∈ Lean214.Numeric144.pairedCodes6,
      Lean214.Numeric144.pairedGainOK 6 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 6 i j)) ∧
    ((∀ code ∈ Lean214.Numeric144.pairedCodes7,
      Lean214.Numeric144.pairedGainOK 7 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 7 i j)) ∧
    ((∀ code ∈ Lean214.Numeric144.pairedCodes8,
      Lean214.Numeric144.pairedGainOK 8 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 8 i j)) ∧
    ((∀ code ∈ Lean214.Numeric144.pairedCodes9,
      Lean214.Numeric144.pairedGainOK 9 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 9 i j)) := by sorry
