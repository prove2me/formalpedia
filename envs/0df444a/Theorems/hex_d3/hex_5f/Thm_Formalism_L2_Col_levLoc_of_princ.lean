-- Prove2me | Theorems.hex_d3.hex_5f.Thm_Formalism_L2_Col_levLoc_of_princ
-- name    : Formalism.L2.Col.levLoc_of_princ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:06:15.373405+00:00
-- url     : https://prove2.me/theorems/d35f4f45-535f-5b66-baf1-c0ebeb1e42fe
-- title:
--   Col: lev Loc of princ
-- statement:
--   The Col construction uses the lev Loc of princ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L46-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L46-L129

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))

theorem Formalism.L2.Col.levLoc_of_princ (v : HeightOneSpectrum (𝓞 F)) (g : ℕ) (hT : v ∉ plUnder F ST)
    (hg : ∀ w ∈ SG, IsOver v w → (g : 𝓞 E) ∈ w.asIdeal) (x : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (hx : x ∈ levelVL hc.sig (1 : Matrix (Fin n) (Fin n) E) v (baseLb E n ST))
    (hp : ∀ y ∈ Formalism.L2.Herm.locL v (baseLb E n ST), ∃ z ∈ Formalism.L2.Herm.locL v (baseLb E n ST),
      (x : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ y - y = (g : E ⊗[F] v.adicCompletion F) • z) :
    x ∈ levLoc hc n ST SG H v := by sorry
