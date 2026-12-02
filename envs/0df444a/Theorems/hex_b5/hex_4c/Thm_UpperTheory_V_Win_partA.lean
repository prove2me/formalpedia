-- Prove2me | Theorems.hex_b5.hex_4c.Thm_UpperTheory_V_Win_partA
-- name    : UpperTheory.V.Win.partA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:30:08.599576+00:00
-- url     : https://prove2.me/theorems/b54c70b9-6acf-5d6a-ba44-39fae11654fc
-- title:
--   Win: part A
-- statement:
--   The Win construction uses the part A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/PartA.lean#L24-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/PartA.lean#L24-L78

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_aa.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Exc
import Definitions.hex_2f.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Layerex
import Definitions.hex_7d.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Layerdisc
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Rootdeg
import Definitions.hex_d5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Point2
import Definitions.hex_a1.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Logs
import Definitions.hex_59.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Vvat
import Definitions.hex_e3.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Final
import Definitions.hex_10.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_PartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win

theorem UpperTheory.V.Win.partA :
    ∀ CK : ℝ, 0 < CK → LemmaK CK → ∀ (M : AbF) (R : ℕ) (J Ct eps A1 : ℝ), 0 < J → 0 ≤ Ct → 0 < eps →
      ∃ x0 : ℝ, ∀ e t : ℝ → ℕ, admitted A1 Ct e t → ∀ (X : ℝ) (q d : ℕ), PrimePair M.m q d →
        Real.log ((q : ℝ) * d) ≤ X ^ (eps / (4 * J)) →
        ∀ (L₀ : Type) [Field L₀] [NumberField L₀], TwoBase M q d L₀ → ABound 2 R L₀ →
          ∃ Exc : Finset ℕ, Exc.card ≤ R ∧ ∀ x ≥ x0, X ^ (1 / J) ≤ x → x ≤ X → Good (eps / (2 * CK)) Ct Exc x →
            BaAt M eps e t q d x := by sorry
