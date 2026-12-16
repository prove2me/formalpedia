-- Prove2me | Theorems.hex_cd.hex_9b.Thm_UpperTheory_labelSetGeo_of_even_of_rankOK_of_not_dvd_discr
-- name    : UpperTheory.labelSetGeo_of_even_of_rankOK_of_not_dvd_discr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:39:46.04959+00:00
-- url     : https://prove2.me/theorems/cd9bc154-15d6-5d80-8169-af915dcaf17f
-- title:
--   Upper Theory: label Set Geo of even of rank OK of not dvd discr
-- statement:
--   The Upper Theory construction uses the label Set Geo of even of rank OK of not dvd discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/LabelSetGeoOfEvenOfRankOKOfNotDvdDiscr.lean#L25-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/LabelSetGeoOfEvenOfRankOKOfNotDvdDiscr.lean#L25-L86

import Mathlib
import Definitions.hex_99.hex_89.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowDefs
import Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFlagS
import Definitions.hex_73.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionNondegenerateModMaximalIdealIntegralCStatement
import Definitions.hex_9f.hex_47.Def_Development_AutomorphicArithmetic_OrbitLabellings_LabelSetGeoOfLabelSetArith
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_OrbitLabellings_LabelSetEvOfGeoOfNotDvdDiscr
import Definitions.hex_fc.hex_82.Def_Development_AutomorphicArithmetic_OrbitLabellings_BlkMemSSelfConjugatePlacesOfCMDatum
import Definitions.hex_fd.hex_f6.Def_Development_AutomorphicArithmetic_OrbitLabellings_ValBlocksSOfBlkMemS
import Definitions.hex_ab.hex_27.Def_Development_AutomorphicArithmetic_OrbitLabellings_LabelSetGeoOfEvenOfRankOKOfNotDvdDiscr
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical
open Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF UpperTheory.G2 NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ

theorem UpperTheory.labelSetGeo_of_even_of_rankOK_of_not_dvd_discr :
    (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H)
    (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) →
    ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C)
    (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y →
    y.IsAlg →
    ∀ (Orb : Type) [Fintype Orb] (d : ℕ) [NeZero d] (lab : Formalism.L2.FormalSeriesBounds.LabS E C Orb d) (ha : LabSArith V io ι lab),
    ¬ (V.l : ℤ) ∣ NumberField.discr E → Even d → lab.RankOK Dw → (∀ o s, lab.big o 0 s ↔ Even s.val) → lab.j' < lab.n →
    ∀ (a : (E →+* ℂ) × ℕ → ℕ) (ga : Orb → ZMod d → ℕ → ℕ),
    (∀ o s k', ga o s k' ≠ 0 → 1 ≤ k' ∧ k' ≤ Dw.mult (lab.tau o s)) → WtTieS Dw.mult lab.tau ga (fun τ i => a (τ, i)) →
    ∀ (nW : ℕ) (ν : ℝ), (ν : EReal) ≤ nuLocC C3 (eOf T V) k a nW →
    ∃ (X : ∀ o, RowData C V d (fun _ => lab.II Dw o) (JJ fun _ => lab.II Dw o)) (F : ∀ o, RF.Flag (X o)),
      (∀ o, (X o).n = lab.n ∧ (X o).m = lab.j + lab.j' ∧ (X o).Alt ∧ ∀ s, (X o).rkF 0 s = Dw.mult (lab.tau o s)) ∧
      ValBlocksS lab.hd X F nW ga ν := by sorry
