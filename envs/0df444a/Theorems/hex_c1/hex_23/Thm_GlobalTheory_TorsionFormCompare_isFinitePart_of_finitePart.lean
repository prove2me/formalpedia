-- Prove2me | Theorems.hex_c1.hex_23.Thm_GlobalTheory_TorsionFormCompare_isFinitePart_of_finitePart
-- name    : GlobalTheory.TorsionFormCompare.isFinitePart_of_finitePart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:23.526923+00:00
-- url     : https://prove2.me/theorems/c123865f-59c5-5f7b-9dfd-1e1061050b4c
-- title:
--   Torsion Form Compare: is Finite Part of finite Part
-- statement:
--   The Torsion Form Compare construction uses the is Finite Part of finite Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FinitePartOfIsFinitePart.lean#L130-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FinitePartOfIsFinitePart.lean#L130-L169

import Mathlib
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatIsoUnitGenerator
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatTorsionIsomorphism
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePartOfIsFinitePart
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
open GlobalTheory GlobalTheory.TorsionFormCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.KernelNoTorsion IsLocalRing
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {t : SAB H (Sp R)}

theorem GlobalTheory.TorsionFormCompare.isFinitePart_of_finitePart [IsNoetherianRing R] (P : PELUnif I t) {k : ℕ} (hk : 1 ≤ k)
    (φ : FlatTorsionIsomorphism.FinitePart P k) :
    ∃ (N : Over (Sp R)) (g₀ : GtPt P.D.toPre N) (x₀ : N ⟶ t.G), FlatIsoUnitGenerator.IsFinitePart P.U.toUnifPre k N g₀ x₀ ∧
      ∀ (T : Over (Sp R)) (h : T ⟶ N) (g : FlatTorsionIsomorphism.GtTors P.D.toPre k T), GtPt.IsPull h.left g₀ g.g →
        φ.h T g = h ≫ x₀ := by sorry
