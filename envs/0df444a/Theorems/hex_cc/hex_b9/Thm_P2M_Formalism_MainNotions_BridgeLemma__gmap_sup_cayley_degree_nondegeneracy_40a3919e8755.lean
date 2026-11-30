-- Prove2me | Theorems.hex_cc.hex_b9.Thm_P2M_Formalism_MainNotions_BridgeLemma__gmap_sup_cayley_degree_nondegeneracy_40a3919e8755
-- name    : P2M_Formalism_MainNotions_BridgeLemma__gmap_sup_cayley_degree_nondegeneracy_40a3919e8755
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:09:59.607361+00:00
-- url     : https://prove2.me/theorems/ccb95b25-282a-4baa-97ec-2b5869195436
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  gmap sup cayley degree nondegeneracy 40a3919e8755: P2 M Formalism Main Notions Bridge Lemma  gmap sup cayley degree nondegeneracy 40a3919e8755
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  gmap sup cayley degree nondegeneracy 40a3919e8755 construction uses the P2 M Formalism Main Notions Bridge Lemma  gmap sup cayley degree nondegeneracy 40a3919e8755 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfIsoAutCountGenus.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfIsoAutCountGenus.lean#L21-L23

import Definitions.hex_80.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExtendByIdentitySymmFixOrth
import Definitions.hex_0d.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfIsoAutCountGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__gmap_sup_cayley_degree_nondegeneracy_40a3919e8755 {V : Type} [AddCommGroup V] [Module D.host.E V] [Module (𝓞 D.host.E) V]
    [IsScalarTower (𝓞 D.host.E) D.host.E V] (g : V ≃ₗ[D.host.E] V) (A B : Submodule (𝓞 D.host.E) V) :
    gmap g (A ⊔ B) = gmap g A ⊔ gmap g B := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«gmap_sup_cayley_degree_nondegeneracy» := P2M_Formalism_MainNotions_BridgeLemma__gmap_sup_cayley_degree_nondegeneracy_40a3919e8755
