-- Prove2me | Theorems.hex_c0.hex_c4.Thm_GlobalTheory_MinorShiftJet_block_of_normal_form
-- name    : GlobalTheory.MinorShiftJet.block_of_normal_form
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:13:09.798649+00:00
-- url     : https://prove2.me/theorems/c0c404b5-2ae7-56ae-81f0-cd24d6f623f0
-- title:
--   Minor Shift Jet: block of normal form
-- statement:
--   The Minor Shift Jet construction uses the block of normal form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L317-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/BlockOfNormalForm.lean#L317-L434

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockOfNormalForm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {K : Type} [Field K]
variable {I : Fin 2 → Type} [∀ g, Fintype (I g)]
variable {V : VF K} {d : ℕ} [NeZero d] {J : Fin 2 → Type} [∀ g, Fintype (J g)]

theorem GlobalTheory.MinorShiftJet.block_of_normal_form (X : RowData K V d I J) (g : Fin 2) (a : ZMod d) (i : ℕ)
    (p : Fin X.n → I g) (p' : Fin X.n → I (1 - g)) (hp : Function.Injective p) (hp' : Function.Injective p')
    (n0 : ℕ) (e : Fin n0 → I g → K) (v' : Fin X.n → I (1 - g) → K) (Φ : Fin X.n → Fin n0 → K)
    (hM : X.MConcl g a i (fun b x => if x = p b then 1 else 0) (fun b x => if x = p' b then 1 else 0)
      n0 e v' Φ) (hn : n0 ≤ X.n) (h1 : MvPowerSeries (PVar n0) K)
    (hR : hRows n0 (X.hGood g a i hn e v') = hP K V.l i n0 h1) :
    ∃ (S : ∀ g, Sys (X.G g)) (t : ∀ g, I g → MvPowerSeries (I g) K), (∀ g, (S g).IsT (t g)) ∧
      ∃ hr tt tt' : Fin X.n → MvPowerSeries (PVar X.n) K, BiHyp V.l i n0 X.n hn hr tt tt' h1 ∧
        ∀ y : ℕ, ∃ gr : Fin X.n → MvPowerSeries (WV I) K, (∀ ρ, gr ρ ∈ IntGerm V t) ∧
          V.v (ValOf X.hL (letterDet K g p ^ (V.l ^ i * y) * letterDet K (1 - g) p' ^ y)
            (fun _ => some (g, a, a + (i : ZMod d))) gr) ≤
          V.v (jetAt0 (detL K X.n ^ (V.l ^ i * y) * detR K X.n ^ y) (BiF V.l i n0 X.n y hr tt tt')) := by sorry
