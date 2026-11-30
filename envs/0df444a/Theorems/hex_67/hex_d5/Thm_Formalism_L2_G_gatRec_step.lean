-- Prove2me | Theorems.hex_67.hex_d5.Thm_Formalism_L2_G_gatRec_step
-- name    : Formalism.L2.G.gatRec_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:12.872634+00:00
-- url     : https://prove2.me/theorems/67d59278-a519-5b27-8259-afb9fb4d4992
-- title:
--   G: gat Rec step
-- statement:
--   The G construction uses the gat Rec step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/LevelGatherings.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/LevelGatherings.lean#L52-L57

import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_09.hex_62.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_LevelGatherings
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
variable (D : D7) (u : D.what₂.Word) (h : D.R.MA)
    (hS : HidaSetting p (orderOf (zPsi D.R.toFrame h)) W Qq O Kf ι σ j w) (r : ℕ)
    (L : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u))
    (I : LocId L p (nOrb (zPsi D.R.toFrame h)) W Qq) (ψ : Formalism.L2.Herm.awayFrom₂ L p →* Oˣ)
    (y : compL L p → UPts D.sp.cm.sig D.sp.gram0 (Formalism.L2.Herm.Af D.host.F)) (e : ℕ)

theorem Formalism.L2.G.gatRec_step (v : Fin (gatRec D u h hS r L I ψ y e).P.nV) (s : Fin ((gatRec D u h hS r L I ψ y e).P.n' v)) :
    ((D.eTau (gatRec_pos D u h hS r L I ψ y e ⟨v, posAdd s 1⟩) : D.R.Psi) : D.R.GG) =
      ((D.eTau (gatRec_pos D u h hS r L I ψ y e ⟨v, s⟩) : D.R.Psi) : D.R.GG) * ((c0, h) : D.R.GG) * D.R.cc := by sorry
