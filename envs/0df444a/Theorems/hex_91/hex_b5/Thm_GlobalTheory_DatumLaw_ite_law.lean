-- Prove2me | Theorems.hex_91.hex_b5.Thm_GlobalTheory_DatumLaw_ite_law
-- name    : GlobalTheory.DatumLaw.ite_law
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:22:07.454607+00:00
-- url     : https://prove2.me/theorems/91b55257-5781-511b-b558-b1ce5c4cd612
-- title:
--   Datum Law: ite law
-- statement:
--   The Datum Law construction uses the ite law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L635-L641
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L635-L641

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
open Classical

theorem GlobalTheory.DatumLaw.ite_law {G Y K : Type} [Group G] [Field K] (J : Subgroup G) (act : G → Y → Y) (hact : ∀ g x, act g⁻¹ (act g x) = x)
    (S : Y → Prop) (val : Y → K) (μ lam : G → K)
    (h : ∀ g ∈ J, ∀ x, S x → S (act g x) ∧ val (act g x) * μ g = lam g * val x) {g : G} (hg : g ∈ J) (x : Y) :
    (if S (act g x) then val (act g x) else 0) * μ g = lam g * if S x then val x else 0 := by sorry
