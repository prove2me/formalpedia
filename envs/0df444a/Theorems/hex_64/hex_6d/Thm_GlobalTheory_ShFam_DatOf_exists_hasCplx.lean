-- Prove2me | Theorems.hex_64.hex_6d.Thm_GlobalTheory_ShFam_DatOf_exists_hasCplx
-- name    : GlobalTheory.ShFam.DatOf.exists_hasCplx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:10:39.21998+00:00
-- url     : https://prove2.me/theorems/646d776a-6987-58af-836b-969b4767c4e4
-- title:
--   Dat Of: exists has Cplx
-- statement:
--   The Dat Of construction uses the exists has Cplx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmulMemBase.lean#L459-L556
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmulMemBase.lean#L459-L556

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_82.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemBase
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.DatOf
open NumberField Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.Pj.DatLin
open scoped TensorProduct Pointwise nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ComplexConjugate Matrix
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1600000

theorem GlobalTheory.ShFam.DatOf.exists_hasCplx (D : D7) (S : HSpace D.host.E) (p q : ℕ) (hok : S.SigOK)
    (hpq : ∀ τ ∈ cmTypeOfSqrt D, S.sig τ = (p, q)) (hr : S.rank = p + q) (hI : FormInt D S) :
    ∃ ε : ℤ, ε = 1 ∧ HasCplx D S p q (ε • intForm (formQ D S) hI) := by sorry
