-- Prove2me | Theorems.hex_6a.hex_70.Thm_GlobalTheory_EtaJacobi_card_aboveF
-- name    : GlobalTheory.EtaJacobi.card_aboveF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:30:54.555055+00:00
-- url     : https://prove2.me/theorems/6a7081a3-212b-5ded-bf94-87236a05a084
-- title:
--   Eta Jacobi: card above F
-- statement:
--   The Eta Jacobi construction uses the card above F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EtaEqJacobiSym.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EtaEqJacobiSym.lean#L104-L117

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

theorem GlobalTheory.EtaJacobi.card_aboveF {L : Type} [Field L] [NumberField L] (F : Type) [Field F] [NumberField F]
    [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) :
    (aboveF (L := L) F v).card = (Ideal.primesOver v.asIdeal (𝓞 L)).ncard := by sorry
