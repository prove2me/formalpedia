-- Prove2me | Theorems.hex_68.hex_0c.Thm_UpperTheory_Gal_KunnethLefschetz_G_PX_nzdRes
-- name    : UpperTheory.Gal.KunnethLefschetz.G.PX.nzdRes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:57:06.92875+00:00
-- url     : https://prove2.me/theorems/680c7fde-fb23-5031-95d7-2c0f964ec5c7
-- title:
--   PX: nzd Res
-- statement:
--   The PX construction uses the nzd Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/FlatSectionExtension/NzdRes.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/FlatSectionExtension/NzdRes.lean#L16-L23

import Mathlib
import Definitions.hex_dc.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_ChartRange
import Definitions.hex_03.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_NzdChart
import Definitions.hex_f1.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FlatSectionExtension_NzdRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto UpperTheory.Gal.KunnethLefschetz.G.PX

theorem UpperTheory.Gal.KunnethLefschetz.G.PX.nzdRes :
    ∀ {K : Type} [CommRing K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z} {D : E.LineData Y} {d : ℕ} (B : Blow q i π D d) (β : B.ι) (l : Fin d) (Q : Y.Opens), IsAffineOpen Q → ∀ (h : ⊤ ≤ Q.ι ⁻¹ᵁ (B.c β).C l), (Q.ι.appLE ((B.c β).C l) ⊤ h).hom ((π.appLE (B.V β) ((B.c β).C l) ((B.c β).C_le l)).hom ((B.c β).t l)) ∈ nonZeroDivisors Γ((Q : Scheme.{0}), ⊤) := by sorry
