-- Prove2me | Theorems.hex_68.hex_9e.Thm_QKD_GLLP_bellChange_unitary
-- name    : QKD.GLLP.bellChange_unitary
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:45:03.609877+00:00
-- url     : https://prove2.me/theorems/689e7b59-60a7-5131-ad6a-06045b8f8446
-- title:
--   The Bell change of basis is unitary
-- statement:
--   The Bell change of basis on $n$ Alice--Bob pairs is unitary: $U_{\mathrm{Bell}} U_{\mathrm{Bell}}^{\dagger} = I$.
--
--   Here $U_{\mathrm{Bell}}$ is the $4^n \times 4^n$ matrix whose column labelled by a pair of bit
--   strings $(b, p)$ is the product Bell state with bit-error pattern $b$ and phase-error pattern $p$:
--   its $(u,v)$ amplitude is $0$ unless $v = u \oplus b$, and otherwise $2^{-n/2} (-1)^{u \cdot p}$.
-- source:
--   arXiv:quant-ph/0212066v3 (Gottesman, Lo, Lutkenhaus and Preskill, 'Security of quantum key distribution with imperfect devices'), Section VII, eqs. (10)-(17), stated for the explicit matrices of this intake's definitions. The paper performs these basis changes in operator language in a single line; the formal statements and the proofs are supplied here.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open scoped Matrix ComplexConjugate BigOperators Kronecker ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section

namespace QKD.GLLP

theorem bellChange_unitary (n : ℕ) : bellChange n * (bellChange n)ᴴ = 1 := by
  sorry

end QKD.GLLP
