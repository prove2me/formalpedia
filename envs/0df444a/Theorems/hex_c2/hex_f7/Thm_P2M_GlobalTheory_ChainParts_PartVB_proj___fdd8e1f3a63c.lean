-- Prove2me | Theorems.hex_c2.hex_f7.Thm_P2M_GlobalTheory_ChainParts_PartVB_proj___fdd8e1f3a63c
-- name    : P2M_GlobalTheory_ChainParts_PartVB_proj___fdd8e1f3a63c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T21:55:49.202663+00:00
-- url     : https://prove2.me/theorems/c2f74116-caad-52ff-a242-c0a36b25b0d9
-- title:
--   P2 M Global Theory Chain Parts Part VB proj   fdd8e1f3a63c: P2 M Global Theory Chain Parts Part VB proj   fdd8e1f3a63c
-- statement:
--   The P2 M Global Theory Chain Parts Part VB proj   fdd8e1f3a63c construction uses the P2 M Global Theory Chain Parts Part VB proj   fdd8e1f3a63c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentProjectionVectorBundleRank.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentProjectionVectorBundleRank.lean#L35-L36

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_78.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionVectorBundleRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open GlobalTheory GlobalTheory.ChainParts GlobalTheory.ChainParts.PartVB
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  {n : ℕ} (c : Fin n → Γ(B.X, ⊤)) (a : Fin n → Λ)

theorem P2M_GlobalTheory_ChainParts_PartVB_proj___fdd8e1f3a63c (M : AM B Λ) (h : eA M c a ≫ eA M c a = eA M c a) : proj c a M h ≫ partι c a M = eA M c a := by sorry

alias «GlobalTheory».«ChainParts».«PartVB».«proj_ι» := P2M_GlobalTheory_ChainParts_PartVB_proj___fdd8e1f3a63c
