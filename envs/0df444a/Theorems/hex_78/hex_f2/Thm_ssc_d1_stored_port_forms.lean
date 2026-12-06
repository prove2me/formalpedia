-- Prove2me | Theorems.hex_78.hex_f2.Thm_ssc_d1_stored_port_forms
-- name    : ssc_d1_stored_port_forms
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:02.855177+00:00
-- url     : https://prove2.me/theorems/78f2eee9-cc05-51ff-b026-0cc3b058f858
-- title:
--   Local bit addresses compute the packet selectors and all column forms
-- statement:
--   The stored bit positions translate every row selector and every weighted column sum into the same parent-group assignment used in the mathematical packet. This holds for every list of port bits.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, packet descriptors. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_a7.hex_95.Def_SscPacketStorage

theorem ssc_d1_stored_port_forms {K X R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (ops : Ssc.D1.RingCode X) (read : X→R) (correct : ops.Correct read)
    (g : Fin r) (k : K) (args : List Bool) :
    (∀ weight : Fin n→X, read (ops.formAt args (L.portForm ops g k weight))=
      Finset.univ.sum (fun j => read (weight j)*Ssc.D1.columnValue L.rowSide L.colSide g (L.packetCode g k args) j)) ∧
    ∀ j, (args[L.selectorIndex g k j]?).getD false=Ssc.D1.groupedRead L.rowSide L.colSide g j (L.packetCode g k args) := by sorry
