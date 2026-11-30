-- Prove2me | Theorems.hex_82.hex_6b.Thm_Formalism_MainNotions_BlochKatoDuality_Br_shear_lattice
-- name    : Formalism.MainNotions.BlochKatoDuality.Br.shear_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:12:28.657249+00:00
-- url     : https://prove2.me/theorems/826b5be0-3937-4594-85e4-5af68d916bbc
-- title:
--   Br: shear lattice
-- statement:
--   The Br construction uses the shear lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L310-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L310-L353

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
    [Algebra O LL] [IsFractionRing O LL]
variable {V V' W W' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    [AddCommGroup W] [Module LL W] [Module O W] [IsScalarTower O LL W]
    [AddCommGroup W'] [Module LL W'] [Module O W'] [IsScalarTower O LL W']

theorem Formalism.MainNotions.BlochKatoDuality.Br.shear_lattice (Y : Submodule O V) (hY : Y.FG) (hYs : Submodule.span LL (Y : Set V) = ⊤)
    (T : Submodule O W) (hT : T.FG) (hTs : Submodule.span LL (T : Set W) = ⊤) (ψ : V →ₗ[LL] W) :
    (shear Y T ψ).FG ∧ Submodule.span LL ((shear Y T ψ : Submodule O (V × W)) : Set (V × W)) = ⊤ := by sorry
