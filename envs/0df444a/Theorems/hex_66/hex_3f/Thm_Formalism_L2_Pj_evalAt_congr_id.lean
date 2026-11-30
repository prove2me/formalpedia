-- Prove2me | Theorems.hex_66.hex_3f.Thm_Formalism_L2_Pj_evalAt_congr_id
-- name    : Formalism.L2.Pj.evalAt_congr_id
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:29:47.107121+00:00
-- url     : https://prove2.me/theorems/663f711b-71ea-5c22-9f43-b1e4b7d05507
-- title:
--   Pj: eval At congr id
-- statement:
--   The Pj construction uses the eval At congr id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SpMapAlgHomId.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SpMapAlgHomId.lean#L41-L50

import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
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
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {K : Type} [Field K] {ιB : Type}
variable (pts : ∀ (S : Type) [CommRing S] [Algebra K S], Type)
variable (mapR : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T],
  (S →ₐ[K] T) → pts S → pts T → Prop)
variable {pts mapR}
variable {borR : ∀ {S : Type} [CommRing S] [Algebra K S], (ιB → Sˣ) → pts S → pts S → Prop}
variable {G : Type} [Group G] {actR : ∀ {S : Type} [CommRing S] [Algebra K S], G → pts S → pts S → Prop}

theorem Formalism.L2.Pj.evalAt_congr_id (hWD : EvalWD pts mapR) (hTr : MapTransId pts mapR) {f : Rules pts}
    (hf : IsNatural pts mapR f) {S : Type} [CommRing S] [Algebra K S] {z w : pts S}
    (h₁ : mapR (AlgHom.id K S) z w) (h₂ : mapR (AlgHom.id K S) w z) :
    evalAt pts mapR f z = evalAt pts mapR f w := by sorry
