-- Prove2me | Theorems.hex_60.hex_0e.Thm_GlobalTheory_Heat_SymReg_sum_sum_bilin_regroup
-- name    : GlobalTheory.Heat.SymReg.sum_sum_bilin_regroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:17:03.970698+00:00
-- url     : https://prove2.me/theorems/600eb3af-a20d-51c7-8254-80e14fecb04e
-- title:
--   Sym Reg: sum sum bilin regroup
-- statement:
--   The Sym Reg construction uses the sum sum bilin regroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymbolEntriesRegularAffineOpen.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymbolEntriesRegularAffineOpen.lean#L15-L31

import Mathlib
import Definitions.hex_4f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualOneFormsInvariantFieldsAffineOpenStatement
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_1c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymbolEntriesRegularAffineOpen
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
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Heat GlobalTheory.Heat.SymReg

theorem GlobalTheory.Heat.SymReg.sum_sum_bilin_regroup {I₁ I₂ J₁ J₂ R : Type} [Fintype I₁] [Fintype I₂] [Fintype J₁] [Fintype J₂] [CommRing R]
    (x : I₁ → R) (y : I₂ → R) (L : J₁ → J₂ → R) (u : J₁ → I₁ → R) (w : J₂ → I₂ → R) :
    ∑ i, ∑ j, x i * y j * ∑ a, ∑ e, L a e * u a i * w e j
      = ∑ a, ∑ e, L a e * (∑ i, x i * u a i) * (∑ j, y j * w e j) := by sorry
