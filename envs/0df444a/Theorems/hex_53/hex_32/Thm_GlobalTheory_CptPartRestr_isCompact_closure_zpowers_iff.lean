-- Prove2me | Theorems.hex_53.hex_32.Thm_GlobalTheory_CptPartRestr_isCompact_closure_zpowers_iff
-- name    : GlobalTheory.CptPartRestr.isCompact_closure_zpowers_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:49:20.142088+00:00
-- url     : https://prove2.me/theorems/5332f1a7-c7d4-5948-b351-3232d1cbd083
-- title:
--   Cpt Part Restr: is Compact closure zpowers iff
-- statement:
--   The Cpt Part Restr construction uses the is Compact closure zpowers iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompactPartRestrictedProductIffForall.lean#L109-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompactPartRestrictedProductIffForall.lean#L109-L129

import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
import Definitions.hex_91.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartRestrictedProductIffForall
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CptPartRestr
open Set
open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable {X V : Type} {Y : V → Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [∀ v, Group (Y v)] [∀ v, TopologicalSpace (Y v)] [∀ v, IsTopologicalGroup (Y v)] [∀ v, T2Space (Y v)]
  {pf : ∀ v, X →* Y v} {K : ∀ v, Subgroup (Y v)}

theorem GlobalTheory.CptPartRestr.isCompact_closure_zpowers_iff (hX : GlobalTheory.RestrMeas.IsRestrGroup (GlobalTheory.RestrMeas.noArch X) pf K) (x : X) :
    IsCompact (closure (Subgroup.zpowers x : Set X)) ↔
      ∀ v, IsCompact (closure (Subgroup.zpowers (pf v x) : Set (Y v))) := by sorry
