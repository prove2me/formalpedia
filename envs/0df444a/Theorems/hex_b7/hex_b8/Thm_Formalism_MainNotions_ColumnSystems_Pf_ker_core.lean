-- Prove2me | Theorems.hex_b7.hex_b8.Thm_Formalism_MainNotions_ColumnSystems_Pf_ker_core
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ker_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:06:45.626867+00:00
-- url     : https://prove2.me/theorems/b7b88bfd-7f78-5296-aa31-8315376b8609
-- title:
--   Pf: ker core
-- statement:
--   The Pf construction uses the ker core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L264-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L264-L304

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.ColumnSystems.Pf.ker_core {p : ℕ} {w : O} (hw : Irreducible w) {V : Type} [AddCommGroup V] [Module O V]
    (form : V → V → KK O) (L L₁ : Submodule O V) {n : ℕ} (al be : Fin n → V) (hli : LinearIndependent O al)
    (hA : Submodule.span O (Set.range al) = L) (hB : Submodule.span O (Set.range be) = L)
    (hbil : ∀ a η : Fin n → O, form (∑ i, a i • al i) (∑ i, η i • be i) =
      ∑ i, algebraMap O (KK O) (a i * η i) * form (al i) (be i))
    {D : ℝ} (hG : GoodSub p form L L₁ D) (a : Fin n → O) (ha : (∑ i, a i • al i) ∈ L₁)
    (h0 : ∀ i, vLE p (form (al i) (be i)) D → a i = 0) : a = 0 := by sorry
