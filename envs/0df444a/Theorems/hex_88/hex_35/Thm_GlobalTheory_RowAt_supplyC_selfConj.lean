-- Prove2me | Theorems.hex_88.hex_35.Thm_GlobalTheory_RowAt_supplyC_selfConj
-- name    : GlobalTheory.RowAt.supplyC_selfConj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:41:17.070414+00:00
-- url     : https://prove2.me/theorems/8835f44a-1b9d-5e44-aa21-578627a805e5
-- title:
--   Row At: supply C self Conj
-- statement:
--   The Row At construction uses the supply C self Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RowDataSuppliedAtSelfConjugatePlaces.lean#L32-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RowDataSuppliedAtSelfConjugatePlaces.lean#L32-L79

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_d8.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NuLocCLeNuPlEBaseChange
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetAt0ProdRename
import Definitions.hex_73.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionNondegenerateModMaximalIdealIntegralCStatement
import Definitions.hex_c3.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RowLawFormalStatementsSelfConjugateStatement
import Definitions.hex_32.hex_df.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterBoundSelfConjugateDegreeTwoIntegralCharStatement
import Definitions.hex_38.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlagOfLetterNumberingRowDataStatement
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlacesStatement
import Definitions.hex_01.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowConditionTwoSelfConjugateOfNonDegenerateStatement
import Definitions.hex_84.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSelfConjugatePlaceDataIntChartStatement
import Definitions.hex_9b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartValuesBoundProductsOnPlanesStatement
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowDataSuppliedAtSelfConjugatePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowAt

theorem GlobalTheory.RowAt.supplyC_selfConj : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → y.IsAlg → ∀ (Orb : Type) [Fintype Orb] (lab : LabS E Orb), ArithS V io ι lab → Function.Surjective (fun x : Orb × ZMod 2 => lab.tau x.1 x.2) → lab.RankOK Dw → lab.j' < lab.n → ∀ (a : (E →+* ℂ) × ℕ → ℕ), DomW Dw a → ∀ (nW : ℕ) (ν : ℝ), (ν : EReal) ≤ nuLocC C3 (eOf T V) k a nW → SupplyC V Orb lab.n (lab.j + lab.j') (fun o s => Dw.mult (lab.tau o s)) (fun o s => gap (Dw.mult (lab.tau o s)) fun i => a (lab.tau o s, i)) nW ν := by sorry
