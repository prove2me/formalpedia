-- Prove2me | Theorems.hex_b1.hex_6b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeLetterSources_exists_isEvident
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LatticeLetterSources.exists_isEvident
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:24:02.124018+00:00
-- url     : https://prove2.me/theorems/b16bd05e-3096-50e0-b3e5-bbf632277100
-- title:
--   Lattice Letter Sources: exists is Evident
-- statement:
--   The Lattice Letter Sources construction uses the exists is Evident property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/EvidentLattices/LatticeLetterSources.lean#L100-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/EvidentLattices/LatticeLetterSources.lean#L100-L108

import Mathlib
import Definitions.hex_4f.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamObj
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM
open ReciprocityTheory.ChartRestriction.G.FD (Data DataX Frame LamBasis fdeg)
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticeLetterSources
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] {H : Host E} {l : Level H}
  {c : Coeff l} {nΨ n' : ℕ}
variable {o : LamObj c nΨ n'}

theorem GlobalTheory.IndefiniteRowSideFullHecke.LatticeLetterSources.exists_isEvident (o : LamObj c nΨ n') {f : ℕ} (h₁ : o.xΨ.P.g = f) (h₂ : o.x'.P.g = f)
    (h₃ : o.xB.P.g = f * (nΨ + n')) (U : Matrix (Fin o.xB.P.g) (Fin o.xB.P.g) o.K₁) :
    ∃ L : LamLetters o, L.m = blockSize H nΨ n' ∧ L.U = U ∧ L.IsEvident := by sorry
