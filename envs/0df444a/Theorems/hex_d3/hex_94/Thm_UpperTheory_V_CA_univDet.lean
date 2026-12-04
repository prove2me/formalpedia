-- Prove2me | Theorems.hex_d3.hex_94.Thm_UpperTheory_V_CA_univDet
-- name    : UpperTheory.V.CA.univDet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:06:09.262248+00:00
-- url     : https://prove2.me/theorems/d3944cfb-c996-5651-9d6f-f53e65d5d386
-- title:
--   CA: univ Det
-- statement:
--   The CA construction uses the univ Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/UnivDet.lean#L602-L651
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/UnivDet.lean#L602-L651

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_16.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UQuot
import Definitions.hex_1f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DiffTwoNatural
import Definitions.hex_80.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ClosureIdeal
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_21.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSpan
import Definitions.hex_1a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSurj
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_a4.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ExistsLimitOfSuccessiveDiffMemFiltration
import Definitions.hex_ee.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UnivDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA

theorem UpperTheory.V.CA.univDet :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) l] {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (Dbar : GDet n (ResidueField O) G), PhiCond G l → Dbar.IsCont (maximalIdeal (ResidueField O)) → Module.Finite (ResidueField O) (Dbar.CHQuot ∅) → ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (_ : IsCO O R) (D : GDet n R G), IsUnivDet O Dbar D := by sorry
