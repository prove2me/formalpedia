-- Prove2me | Theorems.hex_94.hex_3d.Thm_MassDataIdxRes_split_transport
-- name    : MassDataIdxRes.split_transport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:54:33.3585+00:00
-- url     : https://prove2.me/theorems/943de03a-c999-577a-8adf-98dbeb83cf7d
-- title:
--   Mass Data Idx Res: split transport
-- statement:
--   The Mass Data Idx Res construction uses the split transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SplitTransport.lean#L27-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SplitTransport.lean#L27-L56

import Mathlib
import Definitions.hex_a3.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocDegOneBelow
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxRes
open NumberField IsDedekindDomain Ideal

theorem MassDataIdxRes.split_transport {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (e : K ≃+* L)
    (l : ℕ) (h : {w : HeightOneSpectrum (𝓞 L) | ((l : ℕ) : 𝓞 L) ∈ w.asIdeal}.ncard = Module.finrank ℚ L) :
    {w : HeightOneSpectrum (𝓞 K) | ((l : ℕ) : 𝓞 K) ∈ w.asIdeal}.ncard = Module.finrank ℚ K := by sorry
