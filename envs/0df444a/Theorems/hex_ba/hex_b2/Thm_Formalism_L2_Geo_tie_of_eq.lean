-- Prove2me | Theorems.hex_ba.hex_b2.Thm_Formalism_L2_Geo_tie_of_eq
-- name    : Formalism.L2.Geo.tie_of_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:34:36.914382+00:00
-- url     : https://prove2.me/theorems/bab28477-6095-57b0-8eb0-be46183c26b6
-- title:
--   Geo: tie of eq
-- statement:
--   The Geo construction uses the tie of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ViewsB.lean#L98-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ViewsB.lean#L98-L104

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)}
  {ng : NgPkg}

theorem Formalism.L2.Geo.tie_of_eq (X : DivX D) (levPr : X.Lev → Finset ℕ) (hlev : ∀ κ, ∀ p ∈ levPr κ, p.Prime)
    (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w) (hT : CompatibleLevelPrimes X levPr hlev U)
    (hHT : ∀ w : Dat D X.Lev, w.Indef → CurveHTDom (U w))
    (I : Type) (dat : I → Dat D X.Lev) (hI : ∀ i, (dat i).Indef) (i : I) {S κ} (hS : (dat i).S = S)
    (hκ : (dat i).κ = κ) : Nonempty (IntegralModelsLocalData.Comparison₂ D (indefiniteDataFamily U I dat hI) i (X.shv S κ)) := by sorry
