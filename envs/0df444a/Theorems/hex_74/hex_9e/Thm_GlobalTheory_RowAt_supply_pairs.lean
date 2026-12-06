-- Prove2me | Theorems.hex_74.hex_9e.Thm_GlobalTheory_RowAt_supply_pairs
-- name    : GlobalTheory.RowAt.supply_pairs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:43:23.948215+00:00
-- url     : https://prove2.me/theorems/749eee33-f893-5530-a7c9-31b01e71f744
-- title:
--   Row At: supply pairs
-- statement:
--   The Row At construction uses the supply pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RowDataSuppliedAtPairsOfPlaces.lean#L25-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RowDataSuppliedAtPairsOfPlaces.lean#L25-L49

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_87.hex_13.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieAxes
import Definitions.hex_d8.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NuLocCLeNuPlEBaseChange
import Definitions.hex_97.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GeZeroOfIsIntegral
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetAt0ProdRename
import Definitions.hex_73.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionNondegenerateModMaximalIdealIntegralCStatement
import Definitions.hex_b3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CartHypOfFormalBiextension
import Definitions.hex_57.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GermsDerivKernelOfFormal
import Definitions.hex_b1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SubstOneVariableUncurryEqSubst
import Definitions.hex_fc.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterBoundPairsOfPlacesIntegralChartStatement
import Definitions.hex_a6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlagOfLetterNumberingRowData
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemChartFamilyAtPlacePairsStatement
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateAndRowConditionTwoPairsOfPlacesStatement
import Definitions.hex_f5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowDataSuppliedAtPairsOfPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowAt

theorem GlobalTheory.RowAt.supply_pairs : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → y.IsAlg → ¬ (V.l : ℤ) ∣ NumberField.discr E → ∀ (Orb : Type) [Fintype Orb] (d : ℕ) [NeZero d] (lab : Lab E Orb d), LabArith V io ι lab → Function.Surjective (fun x : Orb × Fin 2 × ZMod d => lab.tau x.1 x.2.1 x.2.2) → lab.RankOK Dw → lab.j' < lab.n → (∀ o, (Even d ∧ ∀ s : ZMod d, (lab.big o 0 s ↔ Even s.val)) ∨ ∀ s, lab.big o 0 s) → ∀ (a : (E →+* ℂ) × ℕ → ℕ), DomW Dw a → ∀ (nW : ℕ) (ν : ℝ), (ν : EReal) ≤ nuLocC C3 (eOf T V) k a nW → Supply V d Orb Finset.univ lab.n (lab.j + lab.j') lab.big (fun o g s => Dw.mult (lab.tau o g s)) (fun o g s => gap (Dw.mult (lab.tau o g s)) fun i => a (lab.tau o g s, i)) nW ν := by sorry
