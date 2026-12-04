-- Prove2me | Theorems.hex_52.hex_af.Thm_OAI_PiExponent_AlgebraicJetPackets_formalJet_packet_surjective
-- name    : OAI.PiExponent.AlgebraicJetPackets.formalJet_packet_surjective
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:57:50.092082+00:00
-- url     : https://prove2.me/theorems/52afe8a6-cd26-549a-9916-270f774be420
-- title:
--   Weighted packets of a formal logarithmic jet
-- statement:
--   Every prescribed finite packet of coefficients below the weight cutoff is obtained from the formal jet of a polynomial at the given center.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Jets/AlgebraicJetPackets.lean#L181-L202

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

noncomputable section
namespace PiExponent.AlgebraicJetPackets

open MvPolynomial
variable {R : Type*} [CommRing R] {m : ℕ}

theorem formalJet_packet_surjective (c : Fin m → ℂ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    Function.Surjective (fun P : PiExponentApprox.FramePolynomial m =>
      JetGeometry.rationalCoefficientPacket v H (FormalLogJet.formalJet c P)) := by sorry

end PiExponent.AlgebraicJetPackets

end

end OAI
