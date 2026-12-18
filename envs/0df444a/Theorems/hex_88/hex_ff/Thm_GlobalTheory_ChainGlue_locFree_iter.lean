-- Prove2me | Theorems.hex_88.hex_ff.Thm_GlobalTheory_ChainGlue_locFree_iter
-- name    : GlobalTheory.ChainGlue.locFree_iter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T21:56:08.813903+00:00
-- url     : https://prove2.me/theorems/88ff2519-f4d9-5d46-9ca8-f87d30714c53
-- title:
--   Chain Glue: loc Free iter
-- statement:
--   The Chain Glue construction uses the loc Free iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExactFunctorEquivariantChain.lean#L63-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExactFunctorEquivariantChain.lean#L63-L72

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_2f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactFunctorEquivariantChain
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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
noncomputable section
open GlobalTheory GlobalTheory.ChainGlue
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.ChainGlue.locFree_iter (h : (p : Γ((fibI p B).subscheme, ⊤)) = 0) {γ : Γ(B.X, ⊤)} {n : ℕ}
    (hγ : IsRootOfP p γ (p ^ (n + 1))) {F : B.X.Modules} (hF : LocFreeMod γ F) (i : ℕ) (hi : i ≤ n + 1) :
    LocFreeMod (γ ^ p ^ i) ((frobFun p h).obj^[i] F) := by sorry
