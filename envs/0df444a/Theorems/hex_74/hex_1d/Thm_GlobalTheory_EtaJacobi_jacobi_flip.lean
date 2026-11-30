-- Prove2me | Theorems.hex_74.hex_1d.Thm_GlobalTheory_EtaJacobi_jacobi_flip
-- name    : GlobalTheory.EtaJacobi.jacobi_flip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:04:02.155798+00:00
-- url     : https://prove2.me/theorems/741d0a64-fe76-5c15-b7d2-a03b2cbcc2d7
-- title:
--   Eta Jacobi: jacobi flip
-- statement:
--   The Eta Jacobi construction uses the jacobi flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EtaEqJacobiSym.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EtaEqJacobiSym.lean#L11-L18

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped Pointwise
open GlobalTheory GlobalTheory.EtaJacobi

theorem GlobalTheory.EtaJacobi.jacobi_flip {p d : ℕ} (hp : Odd p) (hd : d % 4 = 3) :
    jacobiSym (p : ℤ) d = jacobiSym (-(d : ℤ)) p := by sorry
