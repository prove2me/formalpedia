-- Prove2me | Theorems.hex_58.hex_85.Thm_Eden_descending_radiusPairSpectrum_zero_one
-- name    : Eden.descending_radiusPairSpectrum_zero_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:52:05.16154+00:00
-- url     : https://prove2.me/theorems/58854ec6-6a7f-579b-864c-dcc2067335e6
-- title:
--   Eden: descending radius Pair Spectrum zero one
-- statement:
--   The Eden construction uses the descending radius Pair Spectrum zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/SpectrumTable.lean#L71-L80
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/SpectrumTable.lean#L71-L80

import Definitions.hex_32.hex_3a.Def_Eden_KaplanYorke
import Definitions.hex_3a.hex_bc.Def_Eden_SpectrumTable
set_option autoImplicit true
noncomputable section
open Eden

theorem Eden.descending_radiusPairSpectrum_zero_one {c : ℝ} (hc : 4 < c) :
    descending (radiusPairSpectrum c 0 1) = ![2, 0, -2, -2, -c] := by sorry
