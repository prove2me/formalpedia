-- Prove2me | Theorems.hex_70.hex_93.Thm_GlobalTheory_ShFam_GalCarry_Corr_partner_generic_descends
-- name    : GlobalTheory.ShFam.GalCarry.Corr.partner_generic_descends
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:50:00.262428+00:00
-- url     : https://prove2.me/theorems/7093fae7-4583-5e21-8e11-d0fe054fc186
-- title:
--   Corr: partner generic descends
-- statement:
--   The Corr construction uses the partner generic descends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SideGenericPointLift.lean#L13-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SideGenericPointLift.lean#L13-L38

import Mathlib
import Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_2b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceUniqueLiftAnyField
import Definitions.hex_e8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecMapFieldCancel
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointLift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr

theorem GlobalTheory.ShFam.GalCarry.Corr.partner_generic_descends : ∀ (F : Type) [Field F] [CharZero F] (I I' : Type) (Y : I → Var F) (Y' : I' → Var F)
    (Rel : ∀ (K : Type) [Field K] (i : I) (i' : I'), (Sp K ⟶ (Y i).X) → (Sp K ⟶ (Y' i').X) → Prop), Side Y Y' Rel → ∀ i : I, ∃ (i' : I') (p' : Sp (Y i).Fn ⟶ (Y' i').X),
      p' ≫ (Y' i').str = genericPt (Y i) ≫ (Y i).str ∧
      Rel (AlgebraicClosure (Y i).Fn) i i' (spMap (algebraMap (Y i).Fn (AlgebraicClosure (Y i).Fn)) ≫ genericPt (Y i))
        (spMap (algebraMap (Y i).Fn (AlgebraicClosure (Y i).Fn)) ≫ p') := by sorry
