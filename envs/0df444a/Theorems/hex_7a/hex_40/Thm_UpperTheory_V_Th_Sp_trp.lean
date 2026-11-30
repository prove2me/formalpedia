-- Prove2me | Theorems.hex_7a.hex_40.Thm_UpperTheory_V_Th_Sp_trp
-- name    : UpperTheory.V.Th.Sp.trp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:18.959091+00:00
-- url     : https://prove2.me/theorems/7a4032c0-1a3b-5e17-9b90-7c5940eb666b
-- title:
--   Sp: trp
-- statement:
--   The Sp construction uses the trp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/TrPoly.lean#L6-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/TrPoly.lean#L6-L27

import Mathlib
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Definitions.hex_97.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_TrPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial

theorem UpperTheory.V.Th.Sp.trp :
    ∀ (O : Type) [CommRing O] [IsDomain O] (n : ℕ) (A : Matrix (Fin n) (Fin n) O) (α : Fin n → O) (p : O[X]), A.charpoly = ∏ i, (X - C (α i)) → (aeval A p).trace = ∑ i, p.eval (α i) := by sorry
