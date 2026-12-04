-- Prove2me | Theorems.hex_5b.hex_01.Thm_GlobalTheory_Formalism_L2_Col_QDat_OverOnePrime_conj_notMem
-- name    : GlobalTheory.Formalism.L2.Col.QDat.OverOnePrime.conj_notMem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:30.063399+00:00
-- url     : https://prove2.me/theorems/5b01d844-d479-5461-ad42-7600f669cdf3
-- title:
--   Over One Prime: conj not Mem
-- statement:
--   The Over One Prime construction uses the conj not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean#L118-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean#L118-L126

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.L2.DIV _root_.Formalism.FrobeniusOrbits

theorem GlobalTheory.Formalism.L2.Col.QDat.OverOnePrime.conj_notMem {X : Fields} {Z : QDat X} {p : ℕ} (h : QDat.OverOnePrime Z p)
    {P P' : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Z.Q) (hP' : P' ∈ Z.Q) (h1 : ((p : ℕ) : 𝓞 X.E) ∈ P.asIdeal)
    (h2 : ((p : ℕ) : 𝓞 X.E) ∈ P'.asIdeal) {x : 𝓞 X.E} (hx : (x : X.E) ∈ X.Kq) (hc : IsCoprime x (X.conjO x))
    (hxP : x ∈ P.asIdeal) : X.conjO x ∉ P'.asIdeal := by sorry
