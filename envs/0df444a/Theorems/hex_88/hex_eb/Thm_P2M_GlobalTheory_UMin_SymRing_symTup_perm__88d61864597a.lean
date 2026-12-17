-- Prove2me | Theorems.hex_88.hex_eb.Thm_P2M_GlobalTheory_UMin_SymRing_symTup_perm__88d61864597a
-- name    : P2M_GlobalTheory_UMin_SymRing_symTup_perm__88d61864597a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:55:18.252195+00:00
-- url     : https://prove2.me/theorems/88eba19c-e3b0-57a2-9fc3-fe8da0d72f9b
-- title:
--   P2 M Global Theory UMin Sym Ring sym Tup perm  88d61864597a: P2 M Global Theory UMin Sym Ring sym Tup perm  88d61864597a
-- statement:
--   The P2 M Global Theory UMin Sym Ring sym Tup perm  88d61864597a construction uses the P2 M Global Theory UMin Sym Ring sym Tup perm  88d61864597a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSymmetricFunctionsMemNormalDomain.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSymmetricFunctionsMemNormalDomain.lean#L35-L39

import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_c1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsFunctionsFiniteFlatCoverStatement
import Definitions.hex_43.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListFieldExtensionEqUpToPermStatement
import Definitions.hex_7e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendElementOfFieldEqualizerFaithfullyFlatStatement
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSymmetricFunctionsMemNormalDomain
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.SymRing

theorem P2M_GlobalTheory_UMin_SymRing_symTup_perm__88d61864597a {R : Type} [CommRing R] {N : ℕ} (c : Fin N → R) (σ : Equiv.Perm (Fin N)) :
    symTup (fun b => c (σ b)) = symTup c := by sorry

alias «GlobalTheory».«UMin».«SymRing».«symTup_perm'» := P2M_GlobalTheory_UMin_SymRing_symTup_perm__88d61864597a
