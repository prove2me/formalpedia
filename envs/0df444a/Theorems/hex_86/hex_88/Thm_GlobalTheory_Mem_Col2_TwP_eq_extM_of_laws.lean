-- Prove2me | Theorems.hex_86.hex_88.Thm_GlobalTheory_Mem_Col2_TwP_eq_extM_of_laws
-- name    : GlobalTheory.Mem.Col2.TwP.eq_extM_of_laws
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:35:58.611273+00:00
-- url     : https://prove2.me/theorems/8688946d-4951-5fb0-885f-1a6a880c61b8
-- title:
--   Tw P: eq ext M of laws
-- statement:
--   The Tw P construction uses the eq ext M of laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtMMulVecFix.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtMMulVecFix.lean#L63-L76

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TwP
open GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
variable {A : Type} [CommRing A] {N n : ℕ} (hN : N = n + 1)

theorem GlobalTheory.Mem.Col2.TwP.eq_extM_of_laws (g : Matrix (Fin n) (Fin n) A) (G : Matrix (Fin N) (Fin N) A)
    (h1 : ∀ x, iniH hN (G *ᵥ x) = g *ᵥ iniH hN x) (h2 : ∀ x, (G *ᵥ x) (Br.iL hN) = x (Br.iL hN)) : G = extM hN g := by sorry
