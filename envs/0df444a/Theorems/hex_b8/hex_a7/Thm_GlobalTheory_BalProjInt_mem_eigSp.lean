-- Prove2me | Theorems.hex_b8.hex_a7.Thm_GlobalTheory_BalProjInt_mem_eigSp
-- name    : GlobalTheory.BalProjInt.mem_eigSp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:13:44.485485+00:00
-- url     : https://prove2.me/theorems/b8a77513-4fbd-5274-9457-1248d13af580
-- title:
--   Bal Proj Int: mem eig Sp
-- statement:
--   The Bal Proj Int construction uses the mem eig Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenRankInteriorEqSignature.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenRankInteriorEqSignature.lean#L98-L99

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigRank
import Definitions.hex_b7.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisActionOnModel
import Definitions.hex_48.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTanBasisOfUniqueCombination
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_7d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenRankInteriorEqSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.BalProjInt
open GlobalTheory.ShFam.Pad GlobalTheory.ArLieBase GlobalTheory.BalProj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.BalProjInt.mem_eigSp {O k : Type} [Field k] {n : ℕ} (B : O → Matrix (Fin n) (Fin n) k) (χ : O → k) (c : Fin n → k) :
    c ∈ eigSp B χ ↔ ∀ a, c ᵥ* B a = χ a • c := by sorry
