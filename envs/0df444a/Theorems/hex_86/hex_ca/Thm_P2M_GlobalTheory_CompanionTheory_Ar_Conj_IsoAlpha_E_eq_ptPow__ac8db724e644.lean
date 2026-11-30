-- Prove2me | Theorems.hex_86.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_E_eq_ptPow__ac8db724e644
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_E_eq_ptPow__ac8db724e644
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:12:03.012041+00:00
-- url     : https://prove2.me/theorems/86ca1f3c-b6fc-559c-a672-8ac86091b76e
-- title:
--   P2 M Global Theory Companion Theory Ar Conj Iso Alpha E eq pt Pow  ac8db724e644: P2 M Global Theory Companion Theory Ar Conj Iso Alpha E eq pt Pow  ac8db724e644
-- statement:
--   The P2 M Global Theory Companion Theory Ar Conj Iso Alpha E eq pt Pow  ac8db724e644 construction uses the P2 M Global Theory Companion Theory Ar Conj Iso Alpha E eq pt Pow  ac8db724e644 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlphaBetaIsomorphismTransport.lean#L155-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlphaBetaIsomorphismTransport.lean#L155-L159

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_78.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsoPowOneLawFormulaStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_07.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalLinearTermCompositionStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_d7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransport
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
variable {R : Type} [CommRing R] {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_E_eq_ptPow__ac8db724e644 (p : ℕ) (f : PS R 2 d) :
    E (ptPow R d p (0 : Fin 1)) (pt R d 0) f = ev (n := 2) ![ptPow R d p 0, pt R d 1] f := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Conj».«IsoAlpha».«E_eq_ptPow'» := P2M_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_E_eq_ptPow__ac8db724e644
