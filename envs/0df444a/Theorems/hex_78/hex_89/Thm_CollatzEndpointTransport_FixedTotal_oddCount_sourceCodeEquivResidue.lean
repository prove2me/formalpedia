-- Prove2me | Theorems.hex_78.hex_89.Thm_CollatzEndpointTransport_FixedTotal_oddCount_sourceCodeEquivResidue
-- name    : CollatzEndpointTransport.FixedTotal.oddCount_sourceCodeEquivResidue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T08:51:15.399016+00:00
-- url     : https://prove2.me/theorems/7889e457-dd25-59b4-81a7-48776525448a
-- title:
--   Fixed Total: odd Count source Code Equiv Residue
-- statement:
--   The Fixed Total construction uses the odd Count source Code Equiv Residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/CollatzEndpointTransport-Palomar/blob/9505e8fd59f2b49a2dad269436766319c57b4012/CollatzEndpointTransport/Linear/FixedTotalSourceCoding.lean#L318-L325
-- source:
--   https://github.com/shaikidris/CollatzEndpointTransport-Palomar/blob/9505e8fd59f2b49a2dad269436766319c57b4012/CollatzEndpointTransport/Linear/FixedTotalSourceCoding.lean#L318-L325

import Definitions.hex_dc.hex_70.Def_CollatzEndpointTransport_Linear_FixedTotalWordCorrection
import Definitions.hex_0d.hex_98.Def_CollatzEndpointTransport_Linear_FixedTotalCompositionRecurrence
import Mathlib.Data.Fintype.BigOperators
import Definitions.hex_69.hex_e1.Def_CollatzEndpointTransport_Linear_FixedTotalSourceCoding
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
noncomputable section

theorem CollatzEndpointTransport.FixedTotal.oddCount_sourceCodeEquivResidue
    (M : ℕ) (x : SourceCode M) :
    Terras.oddCount M (sourceCodeEquivResidue M x : ℕ) =
      sourceCodeOddCount x := by sorry
