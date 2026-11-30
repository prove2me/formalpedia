-- Prove2me | Theorems.hex_88.hex_7d.Thm_UpperTheory_RealTr_spnCas
-- name    : UpperTheory.RealTr.spnCas
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:46:03.045929+00:00
-- url     : https://prove2.me/theorems/887db1e3-74ee-4568-8916-0057858a68ec
-- title:
--   Real Tr: spn Cas
-- statement:
--   The Real Tr construction uses the spn Cas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/SpnCas.lean#L129-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/SpnCas.lean#L129-L140

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SpnAdj
import Definitions.hex_bb.hex_36.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfMulSum
import Definitions.hex_c4.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_MultTrOnBot
import Definitions.hex_e9.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SymOfMul
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfBasic
import Definitions.hex_90.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_IsoFacts
import Definitions.hex_d7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_Sl2Core
import Definitions.hex_38.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_TraceRestrictSupDisjoint
import Definitions.hex_90.hex_19.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DominantRearrangementProperties
import Definitions.hex_97.hex_51.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SpnCas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
open UpperTheory.RealTr.SpinCasimir

theorem UpperTheory.RealTr.spnCas :
    ∀ n : ℕ, ∀ (J : Type) [Fintype J] [DecidableEq J] (c : Fin n → Fin n → Matrix J J ℂ) (η : J → Wt n), ClifMod c η → Cas (spn c) = ((3 * nsq (rhoV n) : ℝ) : ℂ) • (1 : Matrix J J ℂ) := by sorry
